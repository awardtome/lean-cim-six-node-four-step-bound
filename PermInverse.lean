import ByteMove
namespace CIM24Perm
open CIM24Canonical CIM24Bridge

theorem subset_ext {i j : Coord} (h : ∀ v, subset i v = subset j v) : i = j := by
  have unique : ∀ a b : Coord, ((List.finRange 6).all fun v => subset a v == subset b v) = true → a = b := by
    native_decide
  apply unique
  apply List.all_eq_true.mpr
  intro v _
  simp [h]

theorem inverse_perm {p : Array Nat} (hp : p ∈ CIM24.allPerms) :
    ∃ q ∈ CIM24.allPerms, (∀ i, ij q (ij p i) = i) ∧ (∀ i, ij p (ij q i) = i) := by
  have ⟨_,hl,hr⟩ := inverseTable_sound hp
  let q := encode (inverseOf p)
  have hq : q ∈ CIM24.allPerms := encode_mem (fun a b e => by
    calc
      a = fOf p (inverseOf p a) := (hr a).symm
      _ = fOf p (inverseOf p b) := congrArg (fOf p) e
      _ = b := hr b)
  have hqval (v : V) : fOf q v = inverseOf p v := fOf_encode _ _
  refine ⟨q,hq,?_,?_⟩
  · intro i
    apply subset_ext
    intro v
    have a := transports_subset hq (ij p i) (fOf p v)
    rw [hqval,hl,transports_subset hp] at a
    exact a
  · intro i
    apply subset_ext
    intro v
    have a := transports_subset hp (ij q i) (fOf q v)
    have b := transports_subset hq i v
    rw [hqval,hr] at a
    rw [hqval] at b
    exact a.trans b

theorem inverse_move {p : Array Nat} (hp : p ∈ CIM24.allPerms) :
    ∃ q ∈ CIM24.allPerms, ∀ (x : UInt64) (i : Coord),
      coordBit (CIM24.move (CIM24.table q) x) i = coordBit x (ij p i) := by
  obtain ⟨q,hq,h,_⟩ := inverse_perm hp
  refine ⟨q,hq,fun x i => ?_⟩
  have e := move_bit hq x (ij p i)
  rwa [h] at e

#print axioms inverse_move
end CIM24Perm
