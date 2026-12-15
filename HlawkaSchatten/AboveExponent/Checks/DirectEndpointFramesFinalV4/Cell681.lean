module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperPaymentsV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell681V2FinalV3
/-! Original actual direct graph, frozen D and both strict pair payments on its closed frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointFramesFinal.Cell681
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed DirectEndpointUpperTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shape_checked : endpointTemplateCheck EndpointFinal.Cell681V2.nodes (8/25) (22880444024777439/5000000000000000) = true := by
  decide +kernel
theorem finite_checked : finitePaymentCheck EndpointFinal.Cell681V2.nodes = true := by
  decide +kernel
theorem values_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell681V2.inputs.toList [p,tau,mu]) :
    List.Forall₂ (fun node value => Contains node.bounds value) EndpointFinal.Cell681V2.nodes
      (values (actualBounds EndpointFinal.Cell681V2.nodes) (8/25) (22880444024777439/5000000000000000) p tau mu) := by
  exact endpoint_values_enclosed (8/25) (22880444024777439/5000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell681V2.graph_checked) shape_checked
theorem payments (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell681V2.inputs.toList [p,tau,mu]) :
    Payments (actualBounds EndpointFinal.Cell681V2.nodes) (8/25) (22880444024777439/5000000000000000) p tau := by
  exact payments_sound (8/25) (22880444024777439/5000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell681V2.graph_checked) shape_checked finite_checked
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointFramesFinal.Cell681
