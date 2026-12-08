import Std

set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24Canonical

abbrev Mask := UInt64
abbrev V := Fin 6
abbrev Coord := Fin 57
abbrev Skeleton := Fin 32768

def subsets : Array Nat :=
  ((List.range 64).filter (fun s => s &&& (s - 1) != 0)).toArray

def subset (i : Coord) (v : V) : Bool := subsets[i.val]!.testBit v.val

def arcIndex (u v : V) : Nat := v.val * (v.val - 1) / 2 + u.val

def orderedArc (m : Skeleton) (u v : V) : Bool :=
  decide (u < v) && m.val.testBit (arcIndex u v)

def imCoord (arc : V → V → Bool) (i : Coord) : Bool :=
  (List.finRange 6).any (fun v => subset i v &&
    (List.finRange 6).all (fun u => !subset i u || u == v || arc u v))

/-- The only possible terminal vertex in an increasing DAG is the maximum vertex in the set. -/
def top (i : Coord) : V :=
  ((List.finRange 6).reverse.find? (subset i)).getD 0

theorem range_mem : ∀ v : V, v ∈ List.finRange 6 := by decide

theorem top_mem : ∀ i : Coord, subset i (top i) = true := by native_decide

theorem le_top : ∀ i : Coord, ∀ u : V, subset i u = true → u ≤ top i := by native_decide

theorem imCoord_at_top (m : Skeleton) (i : Coord) :
    imCoord (orderedArc m) i =
    (List.finRange 6).all (fun u => !subset i u || u == top i || orderedArc m u (top i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [imCoord, List.any_eq_true, List.all_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro ⟨v, _, hv, h⟩
    have e : v = top i := by
      apply Fin.le_antisymm (le_top i v hv)
      by_cases hn : top i ≤ v
      · exact hn
      · 
        have hlt : v.val < (top i).val := Nat.lt_of_not_ge hn
        have hnv : top i ≠ v := fun eq => (Nat.ne_of_lt hlt) (congrArg Fin.val eq).symm
        have hbad := h (top i) (range_mem _)
        simp [top_mem i, hnv, orderedArc, show ¬top i < v from Nat.not_lt_of_ge (Nat.le_of_lt hlt)] at hbad
    simpa [e] using h
  · intro h
    exact ⟨top i, range_mem _, top_mem i, h⟩

/-- The 15 potentially increasing arcs, in the same triangular order as the fast packer. -/
def invArc (j : Fin 15) : V × V :=
  #[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),
    (0,5),(1,5),(2,5),(3,5),(4,5)][j.val]!

theorem invArc_spec : ∀ u v : V, u < v →
    (∃ j : Fin 15, j.val = arcIndex u v ∧ invArc j = (u,v)) := by native_decide

def packSkeleton (f : V → V → Bool) : Skeleton :=
  ⟨((BitVec.ofBoolListLE (List.ofFn (fun j : Fin 15 =>
       f (invArc j).1 (invArc j).2))).cast (by simp) : BitVec 15).toNat, by
     exact BitVec.isLt _⟩

theorem packSkeleton_at (f : V → V → Bool) {u v : V} (h : u < v) :
    (packSkeleton f).val.testBit (arcIndex u v) = f u v := by
  obtain ⟨j, hj, he⟩ := invArc_spec u v h
  rw [← hj]
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 15 =>
    f (invArc j).1 (invArc j).2))).getLsbD j.val = f u v
  simp only [BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [j.isLt, he]

theorem orderedArc_encodes (f : V → V → Bool)
    (hf : ∀ u v, f u v = true → u < v) (u v : V) :
    orderedArc (packSkeleton f) u v = f u v := by
  by_cases h : u < v
  · simp [orderedArc, h, packSkeleton_at f h]
  · have h0 : f u v = false := by
      cases he : f u v with
      | false => rfl
      | true => exact (h (hf u v he)).elim
    simp [orderedArc, h, h0]

#print axioms imCoord_at_top
#print axioms orderedArc_encodes
end CIM24Canonical
