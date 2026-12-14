module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedAuxiliarySoundness
public import HlawkaSchatten.AboveExponent.Checks.ProjectedTrialClose
public import HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell589
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFramesFinal.Cell589
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell589
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinalV2.Batch005
/-! Actual comparison on the original closed cell; physical localization hypotheses are explicit. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell589
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem trial_close {p tau mu : ℝ}
    (hframe : List.Forall₂ Contains EndpointFinal.Cell589V2.inputs.toList [p,tau,mu])
    (hep : ((589/200) : ℝ) ≤ p) (hpE : p ≤ ((59/20) : ℝ))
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
  have hr := (NormalizedFramesFinal.Cell589.normalized_enclosed p tau mu hframe).r_bound.2
  change (normalizedModel p tau 0).r ≤ (((559452579943241/10000000000000000) : ℚ) : ℝ) at hr
  have hc : graphCheck EndpointFinal.Cell589V2.inputs.toList EndpointFinal.Cell589V2.nodes EndpointFinal.Cell589V2.guards = true := by
    simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell589V2.graph_checked
  have hh0 : 0 ≤ ProjectedCoefficientTemplate.v160 (ProjectedCoefficientTemplate.actualBounds EndpointFinal.Cell589V2.nodes) (59321/200000) p tau mu := by
    rw [ProjectedCoefficientTemplate.half0_model]
    change 0 ≤ (((6773307684665889/10000000000000000) : ℚ) : ℝ) - (1/2 : ℝ)
    norm_num
  have hh1 : 0 ≤ ProjectedCoefficientTemplate.v281 (ProjectedCoefficientTemplate.actualBounds EndpointFinal.Cell589V2.nodes) (59321/200000) p tau mu := by
    rw [ProjectedCoefficientTemplate.half1_model]
    change 0 ≤ (1/2 : ℝ) - (((2603017238988241/10000000000000000) : ℚ) : ℝ)
    norm_num
  have hh2 : 0 ≤ ProjectedCoefficientTemplate.v406 (ProjectedCoefficientTemplate.actualBounds EndpointFinal.Cell589V2.nodes) (59321/200000) p tau mu := by
    rw [ProjectedCoefficientTemplate.half2_model]
    change 0 ≤ (1/2 : ℝ) - (((59321/200000) : ℚ) : ℝ)
    norm_num
  apply ProjectedEndpointTemplate.original_projected_trial_close (row := (589,(589/200:ℚ),(559452579943241/10000000000000000:ℚ))) (X := X) (59321/200000) (17856169961296627/5000000000000000) p tau mu hframe hc
    ProjectedEndpointFramesFinal.Cell589.shape_checked ProjectedCoefficientFramesFinal.Cell589.shape_checked (ProjectedEndpointFramesFinal.Cell589.payments p tau mu hframe)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact hh0
  · exact hh1
  · exact hh2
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
  · decide +kernel
  · exact hcost
  · exact hslope

theorem exists_closed_trial {p : ℝ} (hpC : criticalExponent < p)
    (hep : ((589/200) : ℝ) ≤ p) (hpE : p ≤ ((59/20) : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    : ∃ tau mu : ℝ, List.Forall₂ Contains EndpointFinal.Cell589V2.inputs.toList [p,tau,mu] ∧
      cyclicCostPerInput p mu tau = 0 ∧ cyclicCostSlope p mu tau = 0 ∧ mu ≤ sharpReciprocal p := by
  have hep0 : (LocalTrialFramesFinal.Cell589.parameters.e:ℝ) ≤ p := by simpa [LocalTrialFramesFinal.Cell589.parameters] using hep
  have hpE0 : p ≤ (LocalTrialFramesFinal.Cell589.parameters.E:ℝ) := by simpa [LocalTrialFramesFinal.Cell589.parameters] using hpE
  obtain ⟨tau,mu,hframe,ht,hm,hm1,hcost,hslope⟩ := LocalTrialFramedFinal.Cell589.exists_framed_trial hpC hep0 hpE0
  have hA : (7/10:ℝ) < (LocalTrialFramesFinal.Cell589.parameters.A:ℝ) := by norm_num [LocalTrialFramesFinal.Cell589.parameters]
  have hB : (LocalTrialFramesFinal.Cell589.parameters.B:ℝ) ≤ 1 := by norm_num [LocalTrialFramesFinal.Cell589.parameters]
  have hl : (0:ℝ) ≤ (LocalTrialFramesFinal.Cell589.parameters.l:ℝ) := by norm_num [LocalTrialFramesFinal.Cell589.parameters]
  refine ⟨tau,mu,hframe,hcost,hslope,?_⟩
  exact trial_close hframe hep hpE hpC ⟨lt_trans hA ht.1,lt_of_lt_of_le ht.2 hB⟩
    (le_trans hl hm.1.le) hm1.le hcost hslope X hN hdiag hother hW hhead hTV
end HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell589
