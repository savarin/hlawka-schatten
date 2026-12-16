/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Adapters.ActualAlignment
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.ActualEnergyCoupling
public import HlawkaSchatten.AboveExponent.Uniform.Trial.LowerBracket
public import HlawkaSchatten.AboveExponent.Uniform.Trial.UpperBracket

/-! A single chosen root pays stationarity, zero cost, physical curvature and the reciprocal bound. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem bracketed_trial_reciprocal_lower {p lower upper theta : ℝ}
    (hp : criticalExponent < p) (d : BracketedTrial p lower upper) (X : SharpTriple p)
    (hpositive : 0 < inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
      theta * comparisonAlignment p X (cyclicReference p (scalarTrialParameter d.root)))
    (hcurvature : 0 ≤ comparisonForwardCost p d.multiplier X
        (cyclicReference p (scalarTrialParameter d.root)) -
      theta * comparisonReverseCost p d.multiplier X
        (cyclicReference p (scalarTrialParameter d.root))) :
    1 / cyclicConstant p ≤ sharpReciprocal p := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hstationary := d.reference_stationarity hp2
  have hcost := cyclicReference_cost_eq hp2 d.multiplier d.reference_parameter_mem d.cost_zero
  have hclose := sharpTriple_comparison_close hp X d.multiplier theta
    (cyclicReference p (scalarTrialParameter d.root)) hstationary hcost hpositive hcurvature
  exact (d.reciprocal_lower hp2).trans hclose

theorem lower_row_reciprocal_lower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : criticalExponent < analysisValue Rows.loP x) (X : SharpTriple (analysisValue Rows.loP x))
    (hN : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.loP x) (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm (analysisValue Rows.loP x) (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m /
        lpNorm (analysisValue Rows.loP x) (stationarityPair X.inputs i))) ≤ (17 / 25 : ℝ)) :
    1 / cyclicConstant (analysisValue Rows.loP x) ≤ sharpReciprocal (analysisValue Rows.loP x) := by
  obtain ⟨d⟩ := lower_row_trial hx hp
  exact bracketed_trial_reciprocal_lower hp d X
    (lower_trial_closing_positive hx d X hN hdiag hoff)
    (lower_trial_comparison_curvature hx d X hN X.input_le_one hdiag hoff hW hhead hTV)

theorem upper_row_reciprocal_lower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : criticalExponent < analysisValue Rows.upP x) (X : SharpTriple (analysisValue Rows.upP x))
    (hN : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.upP x) (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm (analysisValue Rows.upP x) (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m /
        lpNorm (analysisValue Rows.upP x) (stationarityPair X.inputs i))) ≤ (17 / 25 : ℝ)) :
    1 / cyclicConstant (analysisValue Rows.upP x) ≤ sharpReciprocal (analysisValue Rows.upP x) := by
  obtain ⟨d⟩ := upper_row_trial hx
  exact bracketed_trial_reciprocal_lower hp d X
    (upper_trial_closing_positive hx d X hN hdiag hoff)
    (upper_trial_comparison_curvature hx d X hN X.input_le_one hdiag hoff hW hhead hTV)

theorem upper_row_reciprocal_lower_at_seventy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxA : (8 / 25 : ℝ) ≤ x)
    (hp : criticalExponent < analysisValue Rows.upP x) (X : SharpTriple (analysisValue Rows.upP x))
    (hN : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.upP x) (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm (analysisValue Rows.upP x) (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m /
        lpNorm (analysisValue Rows.upP x) (stationarityPair X.inputs i))) ≤ (7 / 10 : ℝ)) :
    1 / cyclicConstant (analysisValue Rows.upP x) ≤ sharpReciprocal (analysisValue Rows.upP x) := by
  obtain ⟨d⟩ := upper_row_trial hx
  exact bracketed_trial_reciprocal_lower hp d X
    (upper_trial_closing_positive hx d X hN hdiag hoff)
    (upper_trial_comparison_curvature_at_seventy hx hxA d X hN X.input_le_one hdiag hoff hW hhead hTV)

end HlawkaSchatten.AboveExponent.Uniform
