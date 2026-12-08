import CoreDefs
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24
theorem checkedRoutes : routeOK = true := by native_decide
theorem checkedCuts : cutOK = true := by native_decide
#print axioms checkedRoutes
#print axioms checkedCuts
end CIM24
