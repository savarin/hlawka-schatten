module
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFrame
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell799V2FinalV3
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFramesFinal.Cell799
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed DirectCoefficientTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shape_checked : directTemplateCheck EndpointFinal.Cell799V2.nodes (8/25) = true := by
  decide +kernel

theorem values_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell799V2.inputs.toList [p,tau,mu]) :
    List.Forall₂ (fun node value => Contains node.bounds value) (EndpointFinal.Cell799V2.nodes.take 754)
      (values (actualBounds EndpointFinal.Cell799V2.nodes) (8/25) p tau mu) := by
  exact direct_values_enclosed (8/25) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell799V2.graph_checked) shape_checked
end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFramesFinal.Cell799
