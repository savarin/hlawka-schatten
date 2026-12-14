module
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell541V2
/-! Kernel-paid complete first cell of the final endpoint family. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
open HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
-- The complete frozen graph includes every primitive and every power fence.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem graph_checked : indexedGraphCheck inputs nodes guards = true := by
  rw [indexedGraphCheck_eq]
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
