module
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell541V2CheckedList
public import HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuardsV2
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
open HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
def extraGuards : List HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.Guard := [⟨true, 675⟩, ⟨true, 680⟩, ⟨true, 767⟩, ⟨true, 772⟩, ⟨false, 801⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem extra_checked : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
