/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.ActualPairProduct
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerProjectionEnergy
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperProjectionEnergy
public import HlawkaSchatten.AboveExponent.Uniform.Adapters.SharpPhysicalDomains
public import HlawkaSchatten.AboveExponent.Comparison.PairCoupling
public import HlawkaSchatten.AboveExponent.Comparison.SupportNonnegative

/-! The common physical energy coefficient pays all three actual pair excesses.
Reverse defects and errors may vanish; neither is divided out. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem actual_energy_comparison {p r mu theta Z0 : ℝ} (hp : 2 < p)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (htheta : 0 < theta) (hZ0 : 0 ≤ Z0)
    (X : SharpTriple p)
    (hproduct : ∀ i,
      normSupportDefect p (stationarityPair X.inputs i)
          (stationarityPair (cyclicReference p (scalarTrialParameter r)) i) ^ 2 ≤
        (4 * theta * Z0) * normSupportDefect p
          (stationarityPair (cyclicReference p (scalarTrialParameter r)) i) (stationarityPair X.inputs i) *
            (projectionPairError X.inputs r i (projectionNext i) ^ 2 +
              projectionPairError X.inputs r i (projectionPrev i) ^ 2))
    (henergy : Z0 * (∑ i, (projectionPairError X.inputs r i (projectionNext i) ^ 2 +
        projectionPairError X.inputs r i (projectionPrev i) ^ 2)) ≤
      (∑ i, (2 - mu) * (normSupportDefect p (X.inputs i)
          (cyclicReference p (scalarTrialParameter r) i) - theta *
            normSupportDefect p (cyclicReference p (scalarTrialParameter r) i) (X.inputs i))) +
      mu * (normSupportDefect p (stationarityTotal X.inputs)
          (stationarityTotal (cyclicReference p (scalarTrialParameter r))) - theta *
            normSupportDefect p (stationarityTotal (cyclicReference p (scalarTrialParameter r)))
              (stationarityTotal X.inputs))) :
    0 ≤ comparisonForwardCost p mu X (cyclicReference p (scalarTrialParameter r)) -
      theta * comparisonReverseCost p mu X (cyclicReference p (scalarTrialParameter r)) := by
  let Y := cyclicReference p (scalarTrialParameter r)
  let A := fun i => normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)
  let B := fun i => normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)
  let Z := fun i => projectionPairError X.inputs r i (projectionNext i) ^ 2 +
    projectionPairError X.inputs r i (projectionPrev i) ^ 2
  let E := (∑ i, (2 - mu) * (normSupportDefect p (X.inputs i) (Y i) - theta *
      normSupportDefect p (Y i) (X.inputs i))) + mu *
    (normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) - theta *
      normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  have hp0 : 0 < p := by linarith only [hp]
  have hY (i : Fin 3) : 0 < lpNorm p (stationarityPair Y i) := by
    change 0 < lpNorm p (stationarityPair (cyclicReference p (scalarTrialParameter r)) i)
    rw [scalarSignedReference_pair_rows hr.le hr15 i, lpNorm_smul hp0,
      scalarPairUnit_norm hp0 hr.le i, abs_of_pos (scalarPairLength_positive (p := p) hr.le), mul_one]
    exact scalarPairLength_positive hr.le
  have hB (i : Fin 3) : 0 ≤ B i :=
    normSupportDefect_nonneg hp _ _ (hY i) (X.pair_pos i)
  have hZ (i : Fin 3) : 0 ≤ Z i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hK : 0 ≤ 4 * theta * Z0 := mul_nonneg (mul_nonneg (by norm_num) htheta.le) hZ0
  have h := comparison_energy_coupling A B Z hB hZ hK htheta hproduct le_rfl henergy
  have heq : E - (∑ i, (A i - theta * B i)) =
      comparisonForwardCost p mu X Y - theta * comparisonReverseCost p mu X Y := by
    dsimp only [E, A, B, comparisonForwardCost, comparisonReverseCost]
    simp only [Fin.sum_univ_three]
    ring
  change 0 ≤ E - (∑ i, (A i - theta * B i)) at h
  rw [heq] at h
  exact h

theorem lower_trial_comparison_curvature {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (X : SharpTriple (analysisValue Rows.loP x))
    (hfloor : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.loP x) (X.inputs i))
    (hupper : ∀ i, lpNorm (analysisValue Rows.loP x) (X.inputs i) ≤ 1)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i j, j ≠ i → 0 ≤ X.inputs i j)
    (hW : ∀ j, 0 ≤ stationarityTotal X.inputs j)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm (analysisValue Rows.loP x) (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm (analysisValue Rows.loP x) (stationarityPair X.inputs i))) ≤
        (17 / 25 : ℝ)) :
    let p := analysisValue Rows.loP x
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.loV x)
    let Y := cyclicReference p (scalarTrialParameter d.root)
    0 ≤ comparisonForwardCost p d.multiplier X Y - theta * comparisonReverseCost p d.multiplier X Y := by
  let p := analysisValue Rows.loP x
  let theta := scalarReferenceTheta p d.root (analysisValue MainRows.loV x)
  let Z0 := 1 / (2 * (scalarReferenceU p d.root * analysisValue MainRows.loZ x))
  have hp : 2 < p := by dsimp only [p]; rw [lower_row_exponent x]; linarith only [hx.1]
  have hp0 : 0 < p := by linarith only [hp]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hparams := lower_main_row_parameters_positive hx
  have hu : 0 < scalarReferenceU p d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := p) d.root_pos.le hr15).2.1 _
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * d.root := by linarith only [d.root_pos]
  have htheta : 0 < theta := by
    dsimp only [theta, scalarReferenceTheta]
    exact mul_pos (mul_pos hparams.1 hh) (div_pos hu ha)
  have hZ0 : 0 ≤ Z0 := (div_pos (by norm_num) (mul_pos (by norm_num) (mul_pos hu hparams.2.1))).le
  apply actual_energy_comparison hp d.root_pos hr15 htheta hZ0 X
  · intro i
    exact lower_trial_actual_pair_product hx d X i (hhead i) (hTV i)
  · have he := lower_trial_projection_energy hx d X.inputs (fun i => lpNorm p (X.inputs i))
      hfloor hupper (fun i => sharp_input_unit_powerSum hp0 X i) hdiag hoff
      (sharp_total_nonnegative X hW) (sharp_total_unit_powerSum hp0 X)
    simpa only [projectionTotal_eq_stationarityTotal, scalarSignedReference_total hp d.root_pos hr15] using he

theorem upper_trial_comparison_curvature {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (X : SharpTriple (analysisValue Rows.upP x))
    (hfloor : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.upP x) (X.inputs i))
    (hupper : ∀ i, lpNorm (analysisValue Rows.upP x) (X.inputs i) ≤ 1)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i j, j ≠ i → 0 ≤ X.inputs i j)
    (hW : ∀ j, 0 ≤ stationarityTotal X.inputs j)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm (analysisValue Rows.upP x) (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm (analysisValue Rows.upP x) (stationarityPair X.inputs i))) ≤
        (17 / 25 : ℝ)) :
    let p := analysisValue Rows.upP x
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.upV x)
    let Y := cyclicReference p (scalarTrialParameter d.root)
    0 ≤ comparisonForwardCost p d.multiplier X Y - theta * comparisonReverseCost p d.multiplier X Y := by
  let p := analysisValue Rows.upP x
  let theta := scalarReferenceTheta p d.root (analysisValue MainRows.upV x)
  let Z0 := 1 / (2 * (scalarReferenceU p d.root * analysisValue MainRows.upZ x))
  have hp : 2 < p := by dsimp only [p]; rw [upper_row_exponent x]; linarith only [hx.1]
  have hp0 : 0 < p := by linarith only [hp]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hparams := upper_main_row_parameters_positive hx
  have hu : 0 < scalarReferenceU p d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := p) d.root_pos.le hr15).2.1 _
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * d.root := by linarith only [d.root_pos]
  have htheta : 0 < theta := by
    dsimp only [theta, scalarReferenceTheta]
    exact mul_pos (mul_pos hparams.1 hh) (div_pos hu ha)
  have hZ0 : 0 ≤ Z0 := (div_pos (by norm_num) (mul_pos (by norm_num) (mul_pos hu hparams.2.1))).le
  apply actual_energy_comparison hp d.root_pos hr15 htheta hZ0 X
  · intro i
    exact upper_trial_actual_pair_product hx d X i (hhead i) (hTV i)
  · have he := upper_trial_projection_energy hx d X.inputs (fun i => lpNorm p (X.inputs i))
      hfloor hupper (fun i => sharp_input_unit_powerSum hp0 X i) hdiag hoff
      (sharp_total_nonnegative X hW) (sharp_total_unit_powerSum hp0 X)
    simpa only [projectionTotal_eq_stationarityTotal, scalarSignedReference_total hp d.root_pos hr15] using he

theorem upper_trial_comparison_curvature_at_seventy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxA : (8 / 25 : ℝ) ≤ x)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (X : SharpTriple (analysisValue Rows.upP x))
    (hfloor : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.upP x) (X.inputs i))
    (hupper : ∀ i, lpNorm (analysisValue Rows.upP x) (X.inputs i) ≤ 1)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i j, j ≠ i → 0 ≤ X.inputs i j)
    (hW : ∀ j, 0 ≤ stationarityTotal X.inputs j)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm (analysisValue Rows.upP x) (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm (analysisValue Rows.upP x) (stationarityPair X.inputs i))) ≤
        (7 / 10 : ℝ)) :
    let p := analysisValue Rows.upP x
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.upV x)
    let Y := cyclicReference p (scalarTrialParameter d.root)
    0 ≤ comparisonForwardCost p d.multiplier X Y - theta * comparisonReverseCost p d.multiplier X Y := by
  let p := analysisValue Rows.upP x
  let theta := scalarReferenceTheta p d.root (analysisValue MainRows.upV x)
  let Z0 := 1 / (2 * (scalarReferenceU p d.root * analysisValue MainRows.upZ x))
  have hp : 2 < p := by dsimp only [p]; rw [upper_row_exponent x]; linarith only [hx.1]
  have hp0 : 0 < p := by linarith only [hp]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hparams := upper_main_row_parameters_positive hx
  have hu : 0 < scalarReferenceU p d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := p) d.root_pos.le hr15).2.1 _
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * d.root := by linarith only [d.root_pos]
  have htheta : 0 < theta := by
    dsimp only [theta, scalarReferenceTheta]
    exact mul_pos (mul_pos hparams.1 hh) (div_pos hu ha)
  have hZ0 : 0 ≤ Z0 := (div_pos (by norm_num) (mul_pos (by norm_num) (mul_pos hu hparams.2.1))).le
  apply actual_energy_comparison hp d.root_pos hr15 htheta hZ0 X
  · intro i
    exact upper_trial_actual_pair_product_at_seventy hx hxA d X i (hhead i) (hTV i)
  · have he := upper_trial_projection_energy hx d X.inputs (fun i => lpNorm p (X.inputs i))
      hfloor hupper (fun i => sharp_input_unit_powerSum hp0 X i) hdiag hoff
      (sharp_total_nonnegative X hW) (sharp_total_unit_powerSum hp0 X)
    simpa only [projectionTotal_eq_stationarityTotal, scalarSignedReference_total hp d.root_pos hr15] using he

end HlawkaSchatten.AboveExponent.Uniform
