import GeoEdge
open Set
namespace CIM24
open CIM24Canonical CIM24Bridge CIM24Perm CIM24Model CIM24Rank CIM24Geometry

def relabelDAG {p : Array Nat} (hp : p ∈ allPerms) (D : DAG) : DAG where
  arc := fun u v => D.arc (fOf p u) (fOf p v)
  rank := fun u => D.rank (fOf p u)
  forward := D.forward
  injective := fun u v e => by
    have n := congrArg (inverseOf p) (D.injective e)
    simpa only [(inverseTable_sound hp).2.1] using n

theorem imset_relabel {p : Array Nat} (hp : p ∈ allPerms) (D : DAG) (i : Coord) :
    imset (relabelDAG hp D) i = imset D (ij p i) := by
  exact (imCoord_relabel (fun u v => @decide (D.arc u v) (Classical.propDecidable _)) hp i).symm

noncomputable def pull (p : Array Nat) : CIM24Geometry.Point Coord →ₗ[ℝ] CIM24Geometry.Point Coord where
  toFun x i := x (ij p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (p : Array Nat) (x : CIM24Geometry.Point Coord) (i : Coord) :
    pull p x i = x (ij p i) := rfl

theorem pull_left_inv {p q : Array Nat} (h : ∀ i, ij p (ij q i) = i)
    (x : CIM24Geometry.Point Coord) : pull q (pull p x) = x := by
  funext i
  simp only [pull_apply,h]

theorem pull_image_subset {p : Array Nat} (hp : p ∈ allPerms) :
    pull p '' CIM6Points ⊆ CIM6Points := by
  rintro _ ⟨_,⟨_,⟨D,rfl⟩,rfl⟩,rfl⟩
  exact ⟨imset (relabelDAG hp D),⟨_,rfl⟩,
    funext fun i => by simp only [pull_apply,value,imset_relabel hp D i]⟩

theorem pull_image {p : Array Nat} (hp : p ∈ allPerms) : pull p '' CIM6Points = CIM6Points := by
  obtain ⟨q,hq,h,_⟩ := inverse_perm hp
  refine Subset.antisymm (pull_image_subset hp) ?_
  intro x hx
  use pull q x
  exact ⟨pull_image_subset hq ⟨x,hx,rfl⟩, pull_left_inv h x⟩

theorem transportExtreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E →ₗ[ℝ] E} (inj : Function.Injective F) {s t : Set E}
    (h : IsExtreme ℝ s t) : IsExtreme ℝ (F '' s) (F '' t) := by
  refine ⟨Set.image_mono h.subset,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨a,b,ha,hb,hab,e⟩
  have ez : a • x + b • y = z := by
    apply inj
    simpa only [map_add,map_smul] using e
  exact ⟨x,h.left_mem_of_mem_openSegment hx hy hz ⟨a,b,ha,hb,hab,ez⟩,rfl⟩

theorem pull_edge {p : Array Nat} (hp : p ∈ allPerms) {x y : CIM24Geometry.Point Coord}
    (h : CIMDistance.PolyEdge CIM6Points x y) :
    CIMDistance.PolyEdge CIM6Points (pull p x) (pull p y) := by
  obtain ⟨q,_,_,h'⟩ := inverse_perm hp
  have inj := Function.LeftInverse.injective (pull_left_inv h')
  refine ⟨fun e => h.1 (inj e),?_⟩
  have H := transportExtreme inj h.2
  rw [LinearMap.image_convexHull,pull_image hp] at H
  have seg := image_segment ℝ (pull p).toAffineMap x y
  change pull p '' segment ℝ x y = _ at seg
  rwa [seg] at H

theorem geom_edge_relabel {p : Array Nat} (hp : p ∈ allPerms) {x y : UInt64}
    (h : CIMDistance.PolyEdge CIM6Points (cimPoint x) (cimPoint y)) :
    CIMDistance.PolyEdge CIM6Points (cimPoint (move (table p) x)) (cimPoint (move (table p) y)) := by
  obtain ⟨q,hq,_,h'⟩ := inverse_perm hp
  have eq (a : UInt64) : cimPoint (move (table p) a) = pull q (cimPoint a) := by
    funext i
    have hh := move_bit hp a (ij q i)
    rw [h'] at hh
    simp only [cimPoint,value,pull_apply,hh]
  rw [eq,eq]
  exact pull_edge hq h

#print axioms geom_edge_relabel
end CIM24
