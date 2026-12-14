module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFrameV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell541V2CheckedList
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFramesFinal.Cell541
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed ProjectedCoefficientTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem shape_checked : projectedTemplateCheck EndpointFinal.Cell541V2.nodes (52457/200000) = true := by
  decide +kernel

theorem values_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell541V2.inputs.toList [p,tau,mu]) :
    List.Forall₂ (fun node value => Contains node.bounds value) (EndpointFinal.Cell541V2.nodes.take 503)
      (values (actualBounds EndpointFinal.Cell541V2.nodes) (52457/200000) p tau mu) := by
  exact projected_values_enclosed (52457/200000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell541V2.graph_checked) shape_checked
end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFramesFinal.Cell541
