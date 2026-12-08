import RouteData
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24
theorem dataLoaded : dataLoads = true := by native_decide
theorem coverageChecked : coverCheck = true := by native_decide
theorem nearInsideChecked : insideCheck = true := by native_decide
theorem pathIndexChecked : pathIndexCheck = true := by native_decide
#print axioms coverageChecked
#print axioms pathIndexChecked
end CIM24
