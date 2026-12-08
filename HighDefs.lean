import CoreDefs
import MaskLogic
namespace CIM24

def highClear (x : UInt64) : Bool :=
  (List.range 7).all (fun j => !(x.toBitVec.getLsbD (57 + j)))

def checkedHigh : Bool := (gen tables).toArray.all highClear

theorem highClear_sound {x : UInt64} (h : highClear x = true) (i : Fin 64) (hi : 57 ≤ i.val) :
    CIM24Mask.test x i = false := by
  have hj : i.val - 57 ∈ List.range 7 := List.mem_range.mpr (by have := i.isLt; omega)
  have he := List.all_eq_true.mp h _ hj
  change (!(x.toBitVec.getLsbD (57 + (i.val - 57)))) = true at he
  rw [show 57 + (i.val - 57) = i.val by omega] at he
  change x.toBitVec.getLsbD i.val = false
  simpa using he

theorem clear_of_all (s : Std.HashSet UInt64) (h : s.toArray.all highClear = true) {z : UInt64}
    (hz : z ∈ s) : highClear z = true := by
  obtain ⟨k,hk,he⟩ := Array.mem_iff_getElem.mp (Std.HashSet.mem_toArray.mpr hz)
  exact he ▸ Array.all_eq_true.mp h k hk

attribute [local irreducible] gen tables

theorem generated_bits_injective_of_high (h : checkedHigh = true) {x y : UInt64}
    (hx : x ∈ gen tables) (hy : y ∈ gen tables)
    (e : ∀ i : Fin 57, x.toBitVec.getLsbD i.val = y.toBitVec.getLsbD i.val) : x = y := by
  have clear (z : UInt64) (hz : z ∈ gen tables) : highClear z = true :=
    clear_of_all (gen tables) h hz
  apply CIM24Mask.test_injective
  funext i
  change CIM24Mask.test x i = CIM24Mask.test y i
  by_cases hi : i.val < 57
  · exact e ⟨i.val,hi⟩
  · rw [highClear_sound (clear _ hx) i (by omega), highClear_sound (clear _ hy) i (by omega)]

#print axioms generated_bits_injective_of_high
end CIM24
