module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointPaymentsV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell571V2FinalV2
/-! Final strict small/pair/fixed-D payments on the original closed exponent/reference frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell571
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed ProjectedEndpointTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem shape_checked : endpointTemplateCheck EndpointFinal.Cell571V2.nodes (56747/200000) (856513562530021/250000000000000) = true := by
  decide +kernel

theorem values_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell571V2.inputs.toList [p,tau,mu]) :
    List.Forall₂ (fun node value => Contains node.bounds value) EndpointFinal.Cell571V2.nodes
      (values (actualBounds EndpointFinal.Cell571V2.nodes) (56747/200000) (856513562530021/250000000000000) p tau mu) := by
  exact endpoint_values_enclosed (56747/200000) (856513562530021/250000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell571V2.graph_checked) shape_checked

theorem payments (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell571V2.inputs.toList [p,tau,mu]) :
    Payments (actualBounds EndpointFinal.Cell571V2.nodes) (56747/200000) (856513562530021/250000000000000) p tau := by
  apply payments_sound (56747/200000) (856513562530021/250000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell571V2.graph_checked) shape_checked
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (List.all_eq_true.mp EndpointFinal.Cell571V2.extra_checked) ⟨false,801⟩ (by simp [EndpointFinal.Cell571V2.extraGuards])
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell571
