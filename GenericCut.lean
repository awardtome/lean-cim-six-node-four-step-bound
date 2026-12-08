import Geometry
open Set
namespace CIM24Geometry
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Point (I : Type*) := I → ℝ

noncomputable def value (a : I → Bool) : Point I := fun i => if a i then 1 else 0
def agrees (a b x : I → Bool) : Prop := ∀ j, a j = b j → x j = a j
def intScore (w : I → ℤ) (a x : I → Bool) : ℤ :=
  ∑ i, if x i != a i then w i else 0
noncomputable def lin (w : I → ℤ) (a : I → Bool) : Point I →ₗ[ℝ] ℝ :=
  ∑ i, ((w i : ℝ) * (1-2*value a i)) • CIMDistance.eval i

omit [Fintype I] [DecidableEq I] in
theorem val_inj : Function.Injective (@value I) := by
  intro a b e
  funext i
  have h := congrFun e i
  cases ha : a i <;> cases hb : b i <;> simp_all [value]

theorem score_lin (w : I → ℤ) (a x : I → Bool) :
    (intScore w a x : ℝ) = lin w a (value x) - lin w a (value a) := by
  simp only [intScore,lin, Int.cast_sum, LinearMap.sum_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i <;> cases hx : x i <;>
    simp [ha,hx,value,CIMDistance.eval,LinearMap.smul_apply] <;> ring

/-- An integer certificate on the coordinate-agreement face exposes a true edge.
This theorem does not use a rhombus criterion. -/
theorem edge_of_certificate {bits : Set (I → Bool)} {a b : I → Bool}
    (hab : a ≠ b) (ha : a ∈ bits) (hb : b ∈ bits) (w : I → ℤ)
    (tie : intScore w a b = 0)
    (strict : ∀ x ∈ bits, x ≠ a → x ≠ b → agrees a b x → intScore w a x < 0) :
    CIMDistance.PolyEdge (value '' bits) (value a) (value b) := by
  classical
  let J := {i : I // a i = b i}
  let L : J → Point I →ₗ[ℝ] ℝ := fun j =>
    if a j then CIMDistance.eval j.val else -CIMDistance.eval j.val
  let lk : J → ℝ := fun j => value a j.val
  let M : Unit → Point I →ₗ[ℝ] ℝ := fun _ => lin w a
  let mk : Unit → ℝ := fun _ => lin w a (value a)
  have cuts (x : I → Bool) : value x ∈ CIMDistance.Tight L lk ↔ agrees a b x := by
    constructor
    · intro h j hj
      have hh := h ⟨j,hj⟩
      change L ⟨j,hj⟩ (value x) = lk ⟨j,hj⟩ at hh
      cases ha : a j <;> cases hx : x j <;> simp_all [L,lk,value,CIMDistance.eval]
    · intro h j
      have hj := h j.val j.property
      change L j (value x) = lk j
      cases ha : a j.val <;> simp [L,lk,value,CIMDistance.eval,hj,ha]
  have ta : value a ∈ CIMDistance.Tight L lk := cuts a |>.2 (fun _ _ => rfl)
  have tb : value b ∈ CIMDistance.Tight L lk := cuts b |>.2 (fun _ h => h.symm)
  have eqb : lin w a (value b) = lin w a (value a) := by
    have z := score_lin w a b
    rw [tie,Int.cast_zero] at z
    linarith
  have strict' {x : I → Bool} (hx : x ∈ bits) (hxa : x ≠ a) (hxb : x ≠ b)
      (hcut : value x ∈ CIMDistance.Tight L lk) :
      lin w a (value x) < lin w a (value a) := by
    have e := strict x hx hxa hxb ((cuts x).1 hcut)
    have h : (intScore w a x : ℝ) < 0 := by exact_mod_cast e
    rw [score_lin] at h
    linarith
  refine CIMDistance.cutsEdge (L:=L) (k:=lk) (M:=M) (m:=mk) ?_ ?_ (fun h => hab (val_inj h)) ?_
  · rintro _ ⟨x,_,rfl⟩ j
    change L j (value x) ≤ lk j
    cases ha : a j.val <;> cases hx : x j.val <;> simp [L,lk,value,CIMDistance.eval,ha,hx]
  · rintro _ ⟨⟨x,hx,rfl⟩,hcut⟩ _
    change lin w a (value x) ≤ lin w a (value a)
    by_cases ea : x = a
    · simp [ea]
    by_cases eb : x = b
    · simp [eb,eqb]
    exact (strict' hx ea eb hcut).le
  · ext u
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨x,hx,rfl⟩,hx'⟩,ht⟩
      by_cases ea : x = a
      · exact Or.inl (congrArg value ea)
      by_cases eb : x = b
      · exact Or.inr (congrArg value eb)
      have h := strict' hx ea eb hx'
      have et := ht ()
      change lin w a (value x) = lin w a (value a) at et
      exact (h.ne et).elim
    · rintro (rfl|rfl)
      · exact ⟨⟨⟨a,ha,rfl⟩,ta⟩,fun _ => rfl⟩
      · exact ⟨⟨⟨b,hb,rfl⟩,tb⟩,fun _ => eqb⟩
#print axioms edge_of_certificate
end CIM24Geometry
