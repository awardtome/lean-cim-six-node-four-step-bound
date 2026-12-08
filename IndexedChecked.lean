import IndexedCuts
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24
theorem indexedChecked : cutIndexedOK = true := by native_decide
#print axioms indexedChecked
end CIM24
