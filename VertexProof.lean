import FourSteps
open Set CIM24Hub
namespace CIM24
open CIM24Canonical CIM24Geometry

theorem cube_bound {x : Point Coord} (hx : x ∈ convexHull ℝ CIM6Points) (i : Coord) :
    x i ∈ Icc (0 : ℝ) 1 := by
  have sub : CIM6Points ⊆ {z | z i ∈ Icc (0 : ℝ) 1} := by
    rintro _ ⟨b,_,rfl⟩
    cases hb : b i <;> simp [value,hb]
  have cv : Convex ℝ {z : Point Coord | z i ∈ Icc (0 : ℝ) 1} := by
    intro x hx y hy a b ha hb hab
    exact (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  exact convexHull_min sub cv hx

theorem binary_extreme {x : Point Coord} (hx : x ∈ convexHull ℝ CIM6Points)
    (binary : ∀ i, x i = 0 ∨ x i = 1) : x ∈ (convexHull ℝ CIM6Points).extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  rintro a ha b hb ⟨s,t,hs,ht,hst,eq⟩
  funext i
  have ea := cube_bound ha i
  have eb := cube_bound hb i
  have rh := congrFun eq i
  change s * a i + t * b i = x i at rh
  rcases binary i with h|h
  · have h1 := mul_nonneg hs.le ea.1
    have h2 := mul_nonneg ht.le eb.1
    have zz : s * a i = 0 := by linarith
    exact ((mul_eq_zero.mp zz).resolve_left hs.ne').trans h.symm
  · have na : 0 ≤ s * (1-a i) := mul_nonneg hs.le (sub_nonneg.mpr ea.2)
    have nb : 0 ≤ t * (1-b i) := mul_nonneg ht.le (sub_nonneg.mpr eb.2)
    have e : s * (1-a i) + t * (1-b i) = 0 := by nlinarith only [rh,h,hst]
    have zz : s * (1-a i) = 0 := by linarith
    have o := (mul_eq_zero.mp zz).resolve_left hs.ne'
    linarith

theorem points_eq_vertices :
    CIM6Points = (convexHull ℝ CIM6Points).extremePoints ℝ := by
  refine subset_antisymm ?_ extremePoints_convexHull_subset
  rintro _ ⟨b,hb,rfl⟩
  apply binary_extreme (subset_convexHull ℝ _ ⟨b,hb,rfl⟩)
  intro i
  cases h : b i <;> simp [value,h]

abbrev CIM6Vertex := {x : Point Coord // x ∈ CIM6Points}

noncomputable def vertexStep (v w : CIM6Vertex) : Prop := geometricStep v.val w.val

theorem lift_generated_walk {n : Nat} {x y : UInt64} (h : Walk R n x y)
    (hx : cimPoint x ∈ CIM6Points) (hy : cimPoint y ∈ CIM6Points) :
    Walk vertexStep n ⟨cimPoint x,hx⟩ ⟨cimPoint y,hy⟩ := by
  induction n generalizing y with
  | zero => exact Subtype.ext (congrArg cimPoint h)
  | succ n ih =>
    obtain ⟨c,hc,e⟩ := h
    have cm : cimPoint c ∈ CIM6Points := by
      rcases e with rfl|e
      · exact hy
      · rw [points_eq_vertices]
        apply binary_extreme (e.2.subset (left_mem_segment ℝ _ _))
        intro i
        cases h : CIM24Bridge.coordBit c i <;> simp [cimPoint,value,h]
    exact ⟨⟨cimPoint c,cm⟩,ih hc cm,e.elim (fun ee => Or.inl (congrArg cimPoint ee)) Or.inr⟩

/-- Every pair of vertices in the full six-node characteristic imset polytope connects
by at most four genuine polytope edges (the reflexive relation pads shorter routes). -/
theorem diameter_CIM6_le_four (x y : CIM6Vertex) : Walk vertexStep 4 x y := by
  obtain ⟨x,⟨u,⟨Du,rfl⟩,rfl⟩⟩ := x
  obtain ⟨y,⟨v,⟨Dv,rfl⟩,rfl⟩⟩ := y
  obtain ⟨a,ha,ea⟩ := (CIM24Model.generated_dag_bits_iff (CIM24Model.imset Du)).mpr ⟨Du,rfl⟩
  obtain ⟨b,hb,eb⟩ := (CIM24Model.generated_dag_bits_iff (CIM24Model.imset Dv)).mpr ⟨Dv,rfl⟩
  have ax : cimPoint a ∈ CIM6Points := by
    exact ⟨_,⟨Du,ea.symm⟩,rfl⟩
  have bx : cimPoint b ∈ CIM6Points := by
    exact ⟨_,⟨Dv,eb.symm⟩,rfl⟩
  have H := lift_generated_walk (generated_walk_four ha hb) ax bx
  simpa only [cimPoint,ea,eb] using H

#print axioms diameter_CIM6_le_four
end CIM24
