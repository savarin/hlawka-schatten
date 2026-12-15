module
public import HlawkaSchatten.AboveExponent.Checks.DirectUpperTrialClose
public import HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinalV2.Cell786
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFramesFinalV2.Cell786
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointFramesFinalV4.Cell786
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinalV2.Batch021
/-! Actual comparison on the original closed cell; physical localization hypotheses are explicit. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell786
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem trial_close {p tau mu : ℝ}
    (hframe : List.Forall₂ Contains EndpointFinal.Cell786V2.inputs.toList [p,tau,mu])
    (hep : ((393/100) : ℝ) ≤ p) (hpE : p ≤ ((787/200) : ℝ))
    (hpC : criticalExponent < p) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 7/10)
    : mu ≤ sharpReciprocal p := by
  have hr := (NormalizedFramesFinal.Cell786.normalized_enclosed p tau mu hframe).r_bound.2
  change (normalizedModel p tau 0).r ≤ (((19473176637149/156250000000000) : ℚ) : ℝ) at hr
  have hc : graphCheck EndpointFinal.Cell786V2.inputs.toList EndpointFinal.Cell786V2.nodes EndpointFinal.Cell786V2.guards = true := by
    simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell786V2.graph_checked
  apply DirectEndpointUpperTemplate.original_upper_trial_close (row := (786,(393/100:ℚ),(19473176637149/156250000000000:ℚ))) (X := X) (8/25) (69597104019097467/10000000000000000) p tau mu hframe hc
    DirectEndpointFramesFinal.Cell786.shape_checked DirectCoefficientFramesFinal.Cell786.shape_checked (DirectEndpointFramesFinal.Cell786.payments p tau mu hframe)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (3:ℝ) ≤ (((393/100) : ℚ) : ℝ)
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
    (hep : ((393/100) : ℝ) ≤ p) (hpE : p ≤ ((787/200) : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 7/10)
    : ∃ tau mu : ℝ, List.Forall₂ Contains EndpointFinal.Cell786V2.inputs.toList [p,tau,mu] ∧
      cyclicCostPerInput p mu tau = 0 ∧ cyclicCostSlope p mu tau = 0 ∧ mu ≤ sharpReciprocal p := by
  have hep0 : (LocalTrialFramesFinal.Cell786.parameters.e:ℝ) ≤ p := by simpa [LocalTrialFramesFinal.Cell786.parameters] using hep
  have hpE0 : p ≤ (LocalTrialFramesFinal.Cell786.parameters.E:ℝ) := by simpa [LocalTrialFramesFinal.Cell786.parameters] using hpE
  obtain ⟨tau,mu,hframe,ht,hm,hm1,hcost,hslope⟩ := LocalTrialFramedFinal.Cell786.exists_framed_trial hpC hep0 hpE0
  have hA : (7/10:ℝ) < (LocalTrialFramesFinal.Cell786.parameters.A:ℝ) := by norm_num [LocalTrialFramesFinal.Cell786.parameters]
  have hB : (LocalTrialFramesFinal.Cell786.parameters.B:ℝ) ≤ 1 := by norm_num [LocalTrialFramesFinal.Cell786.parameters]
  have hl : (0:ℝ) ≤ (LocalTrialFramesFinal.Cell786.parameters.l:ℝ) := by norm_num [LocalTrialFramesFinal.Cell786.parameters]
  refine ⟨tau,mu,hframe,hcost,hslope,?_⟩
  exact trial_close hframe hep hpE hpC ⟨lt_trans hA ht.1,lt_of_lt_of_le ht.2 hB⟩
    (le_trans hl hm.1.le) hm1.le hcost hslope X hN hdiag hother hW hhead hTV
end HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell786
