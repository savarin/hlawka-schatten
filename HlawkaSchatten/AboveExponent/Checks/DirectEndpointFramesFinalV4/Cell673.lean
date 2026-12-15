module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddlePaymentsV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell673V2FinalV3
/-! Original actual direct graph, frozen D and both strict pair payments on its closed frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointFramesFinal.Cell673
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed DirectEndpointMiddleTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shape_checked : endpointTemplateCheck EndpointFinal.Cell673V2.nodes (8/25) (46534093869830143/10000000000000000) = true := by
  decide +kernel
theorem finite_checked : finitePaymentCheck EndpointFinal.Cell673V2.nodes = true := by
  decide +kernel
theorem values_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell673V2.inputs.toList [p,tau,mu]) :
    List.Forall₂ (fun node value => Contains node.bounds value) EndpointFinal.Cell673V2.nodes
      (values (actualBounds EndpointFinal.Cell673V2.nodes) (8/25) (46534093869830143/10000000000000000) p tau mu) := by
  exact endpoint_values_enclosed (8/25) (46534093869830143/10000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell673V2.graph_checked) shape_checked
theorem payments (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell673V2.inputs.toList [p,tau,mu]) :
    Payments (actualBounds EndpointFinal.Cell673V2.nodes) (8/25) (46534093869830143/10000000000000000) p tau := by
  exact payments_sound (8/25) (46534093869830143/10000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell673V2.graph_checked) shape_checked finite_checked
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointFramesFinal.Cell673
