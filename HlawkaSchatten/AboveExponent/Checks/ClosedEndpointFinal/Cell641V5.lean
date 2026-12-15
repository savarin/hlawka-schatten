module
public import HlawkaSchatten.AboveExponent.Checks.DirectMiddleTrialClose
public import HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinalV2.Cell641
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFramesFinalV2.Cell641
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointFramesFinalV4.Cell641
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedStage2Tail.AfterCut009
/-! Actual comparison on the original closed cell; physical localization hypotheses are explicit. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell641
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem trial_close {p tau mu : ℝ}
    (hframe : List.Forall₂ Contains EndpointFinal.Cell641V2.inputs.toList [p,tau,mu])
    (hep : ((641/200) : ℝ) ≤ p) (hpE : p ≤ ((321/100) : ℝ))
    (hpC : criticalExponent < p) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    : mu ≤ sharpReciprocal p := by
  have hr := (NormalizedFramesFinal.Cell641.normalized_enclosed p tau mu hframe).r_bound.2
  change (normalizedModel p tau 0).r ≤ (((443859202789213/5000000000000000) : ℚ) : ℝ) at hr
  have hc : graphCheck EndpointFinal.Cell641V2.inputs.toList EndpointFinal.Cell641V2.nodes EndpointFinal.Cell641V2.guards = true := by
    simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell641V2.graph_checked
  apply DirectEndpointMiddleTemplate.original_middle_trial_close (row := (641,(641/200:ℚ),(443859202789213/5000000000000000:ℚ))) (X := X) (8/25) (2635103357730907/625000000000000) p tau mu hframe hc
    DirectEndpointFramesFinal.Cell641.shape_checked DirectCoefficientFramesFinal.Cell641.shape_checked (DirectEndpointFramesFinal.Cell641.payments p tau mu hframe)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (3:ℝ) ≤ (((641/200) : ℚ) : ℝ)
    norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · convert hep using 1 <;> norm_num
  · exact hr
  · linarith only [hep]
  · linarith only [hpE]
  · exact ht
  · exact hmu0
  · exact hmu1
  · norm_num
  · exact hN
  · exact hdiag
  · exact hother
  · exact hW
  · exact hhead
  · exact hTV
  · exact hpC
  · exact hcost
  · exact hslope

theorem exists_closed_trial {p : ℝ} (hpC : criticalExponent < p)
    (hep : ((641/200) : ℝ) ≤ p) (hpE : p ≤ ((321/100) : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    : ∃ tau mu : ℝ, List.Forall₂ Contains EndpointFinal.Cell641V2.inputs.toList [p,tau,mu] ∧
      cyclicCostPerInput p mu tau = 0 ∧ cyclicCostSlope p mu tau = 0 ∧ mu ≤ sharpReciprocal p := by
  have hep0 : (LocalTrialFramesFinal.Cell641.parameters.e:ℝ) ≤ p := by simpa [LocalTrialFramesFinal.Cell641.parameters] using hep
  have hpE0 : p ≤ (LocalTrialFramesFinal.Cell641.parameters.E:ℝ) := by simpa [LocalTrialFramesFinal.Cell641.parameters] using hpE
  obtain ⟨tau,mu,hframe,ht,hm,hm1,hcost,hslope⟩ := LocalTrialFramedFinal.Cell641.exists_framed_trial hpC hep0 hpE0
  have hA : (7/10:ℝ) < (LocalTrialFramesFinal.Cell641.parameters.A:ℝ) := by norm_num [LocalTrialFramesFinal.Cell641.parameters]
  have hB : (LocalTrialFramesFinal.Cell641.parameters.B:ℝ) ≤ 1 := by norm_num [LocalTrialFramesFinal.Cell641.parameters]
  have hl : (0:ℝ) ≤ (LocalTrialFramesFinal.Cell641.parameters.l:ℝ) := by norm_num [LocalTrialFramesFinal.Cell641.parameters]
  refine ⟨tau,mu,hframe,hcost,hslope,?_⟩
  exact trial_close hframe hep hpE hpC ⟨lt_trans hA ht.1,lt_of_lt_of_le ht.2 hB⟩
    (le_trans hl hm.1.le) hm1.le hcost hslope X hN hdiag hother hW hhead hTV
end HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell641
