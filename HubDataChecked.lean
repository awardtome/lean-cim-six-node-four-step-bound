import HubData
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace CIM24
theorem hubsChecked : hubCheck = true := by native_decide
theorem zeroHubChecked : zeroHubCheck = true := by native_decide
theorem intersectionsChecked : allIntersections = true := by native_decide
#print axioms hubsChecked
#print axioms zeroHubChecked
#print axioms intersectionsChecked
end CIM24
