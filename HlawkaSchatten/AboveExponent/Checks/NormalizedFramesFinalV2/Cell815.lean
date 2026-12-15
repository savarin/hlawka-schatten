module
public import HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrameV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell815V2FinalV3
/-! Final actual normalized-model enclosures for the original closed cell815. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell815
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed NormalizedModelFrame
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem shape_checked : normalizedShapeCheck EndpointFinal.Cell815V2.nodes = true := by
  decide +kernel

theorem normalized_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell815V2.inputs.toList [p,tau,mu]) :
    NormalizedModelEnclosed EndpointFinal.Cell815V2.nodes p tau mu := by
  apply normalized_model_enclosed p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell815V2.graph_checked) shape_checked
end HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell815
