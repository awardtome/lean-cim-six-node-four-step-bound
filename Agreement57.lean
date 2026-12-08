import HighChecked
import PackBridge
namespace CIM24
open CIM24Mask CIM24Bridge
attribute [local irreducible] gen tables

theorem agrees_bits_to_mask {a b x : UInt64}
    (ha : a ∈ gen tables) (hx : x ∈ gen tables)
    (h : ∀ i : Fin 57, coordBit a i = coordBit b i → coordBit x i = coordBit a i) :
    (x ^^^ a) &&& ~~~(a ^^^ b) = 0 := by
  apply (agreement a b x).2
  intro i hi
  by_cases hl : i.val < 57
  · exact h ⟨i.val,hl⟩ hi
  · rw [highClear_sound (clear_of_all (gen tables) highChecked hx) i (by omega),
        highClear_sound (clear_of_all (gen tables) highChecked ha) i (by omega)]

#print axioms agrees_bits_to_mask
end CIM24
