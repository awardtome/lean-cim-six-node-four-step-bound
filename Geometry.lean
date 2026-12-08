import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped BigOperators
namespace CIMDistance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def Tight {J : Type*} (L : J → E →ₗ[ℝ] ℝ) (k : J → ℝ) : Set E :=
  {x | ∀ j, L j x = k j}

theorem hullTight {J : Type*} {s : Set E} {L : J → E →ₗ[ℝ] ℝ} {k : J → ℝ}
    (h : ∀ x ∈ s, ∀ j, L j x ≤ k j) :
    convexHull ℝ s ∩ Tight L k = convexHull ℝ (s ∩ Tight L k) := by
  classical
  ext x
  constructor
  · rintro ⟨hx,ht⟩
    rw [convexHull_eq] at hx
    rcases hx with ⟨I,t,w,z,hw,hs,hz,hx⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hs] at hx
    have hpos (i : I) (hi : i ∈ t) (hp : w i ≠ 0) : z i ∈ Tight L k := by
      intro j
      have hl : ∑ i ∈ t, w i * L j (z i) = k j := by
        have he := congrArg (L j) hx
        simp only [map_sum, map_smul, smul_eq_mul] at he
        exact he.trans (ht j)
      have hzsum : ∑ i ∈ t, w i * (k j - L j (z i)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, hl, sub_self]
      have hn : ∀ r ∈ t, 0 ≤ w r * (k j - L j (z r)) :=
        fun r hr => mul_nonneg (hw r hr) (sub_nonneg.mpr (h _ (hz r hr) j))
      have hzj := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzsum i hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hzj).resolve_left hp)).symm
    let u := t.filter (fun i => w i ≠ 0)
    have hu : u ⊆ t := Finset.filter_subset _ _
    have hsu : ∑ i ∈ u, w i = 1 := by
      rw [Finset.sum_subset hu (fun i hit hi => by simpa [u,hit] using hi), hs]
    rw [convexHull_eq]
    refine ⟨I,u,w,z,fun i hi => hw i (hu hi),hsu,?_,?_⟩
    · intro i hi
      exact ⟨hz i (hu hi),hpos i (hu hi) (Finset.mem_filter.mp hi).2⟩
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hsu, ← hx]
      apply Finset.sum_subset hu
      intro i hi hu'
      have hh : w i = 0 := by simpa [u,hi,not_not] using hu'
      simp [hh]
  · intro hx
    refine ⟨convexHull_mono Set.inter_subset_left hx,?_⟩
    intro j
    rw [convexHull_eq] at hx
    rcases hx with ⟨I,t,w,z,_,hs,hz,hx⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hs] at hx
    rw [← hx, map_sum]
    simp only [map_smul,smul_eq_mul]
    calc
      _ = ∑ i ∈ t, w i * k j := Finset.sum_congr rfl (fun i hi => by rw [(hz i hi).2 j])
      _ = k j := by rw [← Finset.sum_mul, hs, one_mul]

theorem tightFace {J : Type*} {s : Set E} {L : J → E →ₗ[ℝ] ℝ} {k : J → ℝ}
    (h : ∀ x ∈ s, ∀ j, L j x ≤ k j) :
    IsExtreme ℝ (convexHull ℝ s) (convexHull ℝ (s ∩ Tight L k)) := by
  rw [← hullTight h]
  refine ⟨Set.inter_subset_left,?_⟩
  have hb (x : E) (hx : x ∈ convexHull ℝ s) (j : J) : L j x ≤ k j := by
    refine convexHull_min (fun z hz => h z hz j) ?_ hx
    intro x hx y hy a b ha hb hab
    change L j (a • x + b • y) ≤ k j
    simp only [map_add,map_smul,smul_eq_mul]
    change L j x ≤ k j at hx
    change L j y ≤ k j at hy
    calc
      _ ≤ a * k j + b * k j :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  rintro x hx y hy z ⟨_,hz⟩ ⟨a,b,ha,hpb,hab,rfl⟩
  refine ⟨hx,fun j => ?_⟩
  have hxj := hb x hx j
  have hyj := hb y hy j
  have hzj : a * L j x + b * L j y = k j := by
    have t := hz j
    simpa only [map_add,map_smul,smul_eq_mul] using t
  have hw := mul_nonneg hpb.le (sub_nonneg.mpr hyj)
  apply le_antisymm hxj
  by_contra! ht
  have hs := mul_pos ha (sub_pos.mpr ht)
  have he : a * (k j - L j x) + b * (k j - L j y) = 0 := by
    rw [mul_sub, mul_sub]
    calc
      _ = (a+b)*k j - (a*L j x + b*L j y) := by ring
      _ = 0 := by rw [hab,one_mul,hzj,sub_self]
  linarith

def PolyEdge (s : Set E) (a b : E) : Prop :=
  a ≠ b ∧ IsExtreme ℝ (convexHull ℝ s) (segment ℝ a b)

theorem cutsEdge {J : Type*} {K : Type*} {s : Set E} {a b : E}
    {L : J → E →ₗ[ℝ] ℝ} {k : J → ℝ}
    {M : K → E →ₗ[ℝ] ℝ} {m : K → ℝ}
    (h : ∀ x ∈ s, ∀ j, L j x ≤ k j)
    (g : ∀ x ∈ s ∩ Tight L k, ∀ j, M j x ≤ m j)
    (hab : a ≠ b) (heq : (s ∩ Tight L k) ∩ Tight M m = {a,b}) :
    PolyEdge s a b := by
  refine ⟨hab,?_⟩
  have hh := (tightFace h).trans (tightFace g)
  rw [heq,convexHull_pair] at hh
  exact hh

def eval (i : I) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CIMDistance
