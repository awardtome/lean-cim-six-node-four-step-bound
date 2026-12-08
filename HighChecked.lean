import HighDefs
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace CIM24
theorem highChecked : checkedHigh = true := by native_decide

theorem generated_bits_injective {x y : UInt64}
    (hx : x ∈ gen tables) (hy : y ∈ gen tables)
    (e : ∀ i : Fin 57, x.toBitVec.getLsbD i.val = y.toBitVec.getLsbD i.val) : x = y :=
  generated_bits_injective_of_high highChecked hx hy e

#print axioms generated_bits_injective
end CIM24
