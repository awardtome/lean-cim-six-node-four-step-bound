import PermutationTable
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace CIM24Perm
open CIM24Canonical

def ij (p : Array Nat) (i : Coord) : Coord :=
  Fin.ofNat 57 (CIM24.subindex (CIM24.encSub p CIM24.subs[i.val]!))

def ib (p : Array Nat) (i : Coord) : Bool :=
  CIM24.subindex (CIM24.encSub p CIM24.subs[i.val]!) < 57 &&
    (Array.ofFn (fun v : V => v)).all
      (fun v => subset (ij p i) (fOf p v) == subset i v)

def ii (p : Array Nat) : Bool :=
  (Array.ofFn (fun i : Coord => i)).all fun i => ib p i

theorem coordsMapChecked : CIM24.allPerms.all ii = true := by native_decide

theorem transports_subset {p : Array Nat} (hp : p ∈ CIM24.allPerms) (i : Coord) (v : V) :
    subset (ij p i) (fOf p v) = subset i v := by
  obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp hp
  have h := Array.all_eq_true.mp coordsMapChecked j hj
  rw [e] at h
  have hi : i.val < (Array.ofFn (fun i : Coord => i)).size := by simp
  have hi' := Array.all_eq_true.mp h i.val hi
  simp only [Array.getElem_ofFn] at hi'
  have hv : v.val < (Array.ofFn (fun v : V => v)).size := by simp
  have hv' := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp hi').2 v.val hv
  simpa only [Array.getElem_ofFn, beq_iff_eq] using hv'

theorem ij_injective_check : CIM24.allPerms.all (fun p =>
    let a := Array.ofFn (ij p)
    a.toList.length == (a.toList.eraseDups).length) = true := by native_decide

#print axioms transports_subset
#print axioms ij_injective_check

theorem imCoord_iff (arc : V → V → Bool) (i : Coord) :
    imCoord arc i = true ↔ ∃ v, subset i v = true ∧
      ∀ u, subset i u = true → u ≠ v → arc u v = true := by
  simp only [imCoord, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨v, _, hv, h⟩
    refine ⟨v, hv, ?_⟩
    intro u hu hw
    simpa [hu, hw] using h u (range_mem u)
  · rintro ⟨v, hv, h⟩
    refine ⟨v, range_mem v, hv, ?_⟩
    intro u _
    by_cases hu : subset i u = true
    · by_cases hw : u = v
      · simp [hw]
      · simp [h u hu hw]
    · cases hx : subset i u with
      | false => simp
      | true => exact (hu hx).elim

theorem imCoord_relabel (arc : V → V → Bool) {p : Array Nat} (hp : p ∈ CIM24.allPerms)
    (i : Coord) :
    imCoord arc (ij p i) = imCoord (fun u v => arc (fOf p u) (fOf p v)) i := by
  have ⟨_, hinv, hout⟩ := inverseTable_sound hp
  apply Bool.eq_iff_iff.mpr
  simp only [imCoord_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨inverseOf p v, ?_, ?_⟩
    · rw [← transports_subset hp i (inverseOf p v), hout]
      exact hv
    · intro u hu hne
      rw [hout]
      apply h
      · rwa [transports_subset hp i u]
      · exact fun e => hne (by rw [← e, hinv])
  · rintro ⟨v, hv, h⟩
    refine ⟨fOf p v, ?_, ?_⟩
    · rwa [transports_subset hp i v]
    · intro u hu hne
      have hh := h (inverseOf p u) (by
        rw [← transports_subset hp i (inverseOf p u), hout]; exact hu) (fun e =>
          hne (by rw [← e, hout]))
      simpa only [hout] using hh

#print axioms imCoord_relabel
end CIM24Perm
