module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointPaymentsV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell560V2FinalV2
/-! Final strict small/pair/fixed-D payments on the original closed exponent/reference frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell560
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed ProjectedEndpointTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem shape_checked : endpointTemplateCheck EndpointFinal.Cell560V2.nodes (27587/100000) (3380014674201279/1000000000000000) = true := by
  decide +kernel

theorem values_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell560V2.inputs.toList [p,tau,mu]) :
    List.Forall₂ (fun node value => Contains node.bounds value) EndpointFinal.Cell560V2.nodes
      (values (actualBounds EndpointFinal.Cell560V2.nodes) (27587/100000) (3380014674201279/1000000000000000) p tau mu) := by
  exact endpoint_values_enclosed (27587/100000) (3380014674201279/1000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell560V2.graph_checked) shape_checked

theorem payments (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell560V2.inputs.toList [p,tau,mu]) :
    Payments (actualBounds EndpointFinal.Cell560V2.nodes) (27587/100000) (3380014674201279/1000000000000000) p tau := by
  apply payments_sound (27587/100000) (3380014674201279/1000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell560V2.graph_checked) shape_checked
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (List.all_eq_true.mp EndpointFinal.Cell560V2.extra_checked) ⟨false,801⟩ (by simp [EndpointFinal.Cell560V2.extraGuards])
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell560
