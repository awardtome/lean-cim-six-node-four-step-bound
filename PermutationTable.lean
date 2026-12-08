import Canonical
import CoreDefs
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace CIM24Perm
open CIM24Canonical

def encode (f : V → V) : Array Nat := Array.ofFn (fun v : V => (f v).val)

def fOf (p : Array Nat) (i : V) : V := Fin.ofNat 6 p[i.val]!

def inverseOf (p : Array Nat) (i : V) : V :=
  Fin.ofNat 6 ((p.findIdx? (· == i.val)).getD 0)

def inverseOK (p : Array Nat) : Bool :=
  p.size == 6 &&
  (Array.ofFn (fun i : V => i)).all (fun i =>
    p[i.val]! < 6 && inverseOf p (fOf p i) == i && fOf p (inverseOf p i) == i)

theorem inverseTable : CIM24.allPerms.all inverseOK = true := by native_decide

theorem inverseTable_sound {p : Array Nat} (hp : p ∈ CIM24.allPerms) :
    (∀ i : V, p[i.val]! < 6) ∧
    (∀ i : V, inverseOf p (fOf p i) = i) ∧
    (∀ i : V, fOf p (inverseOf p i) = i) := by
  obtain ⟨k, hk, hkp⟩ := Array.mem_iff_getElem.mp hp
  have h := Array.all_eq_true.mp inverseTable k hk
  rw [hkp] at h
  have hr (i : V) :
      (decide (p[i.val]! < 6) && inverseOf p (fOf p i) == i &&
        fOf p (inverseOf p i) == i) = true := by
    have hi : i.val < (Array.ofFn (fun i : V => i)).size := by simp
    have h' := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i.val hi
    simpa only [Array.getElem_ofFn] using h'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  exact ⟨fun i => (hr i).1.1, fun i => (hr i).1.2, fun i => (hr i).2⟩

def vector (a b c d e f : V) : V → V := fun i => #[a,b,c,d,e,f][i.val]!

def isInj (f : V → V) : Bool :=
  (List.finRange 6).all (fun i => (List.finRange 6).all (fun j => f i != f j || i == j))

theorem isInj_true {f : V → V} (h : Function.Injective f) : isInj f = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  by_cases hij : f i = f j
  · simp [h hij]
  · simp [hij]

theorem checkAllInjectiveVectors :
    ∀ a b c d e f : V, isInj (vector a b c d e f) = true →
      encode (vector a b c d e f) ∈ CIM24.allPerms := by native_decide

theorem encode_mem {f : V → V} (h : Function.Injective f) :
    encode f ∈ CIM24.allPerms := by
  have he : vector (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
    funext i
    have hi : ∀ j : V, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases hi i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have h' := checkAllInjectiveVectors (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  rw [he] at h'
  exact h' (isInj_true h)

theorem fOf_encode (f : V → V) (i : V) : fOf (encode f) i = f i := by
  have hi : i.val < (encode f).size := by simp [encode]
  unfold fOf
  rw [getElem!_pos (encode f) i.val hi]
  simp [encode]

#print axioms encode_mem
#print axioms inverseTable_sound
#print axioms fOf_encode
end CIM24Perm
