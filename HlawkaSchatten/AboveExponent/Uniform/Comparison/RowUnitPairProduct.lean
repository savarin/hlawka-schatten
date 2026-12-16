/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UnitPairProduct
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.SmallPairPrices
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PairEndpointPrices
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairPaymentScale
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairReverseRows

/-! The literal rows pay the full signed pair product at the exact common physical energy coefficient. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem lower_trial_unit_pair_product {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (n : ℝ) (hn : 0 < n) (v : Fin 3 → ℝ) (hv : powerSum (analysisValue Rows.loP x) v = 1)
    (hhead : 0 < v 0) (hTV : pairOffNorm (analysisValue Rows.loP x) v ≤ (17 / 25)) :
    normSupportDefect (analysisValue Rows.loP x) (n • v)
        (scalarPairLength (analysisValue Rows.loP x) d.root •
          largePairReference d.root (scalarReferenceC (analysisValue Rows.loP x) d.root)) ^ 2 ≤
      (4 * scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x) *
        (1 / (2 * (scalarReferenceU (analysisValue Rows.loP x) d.root * analysisValue MainRows.loZ x)))) *
        normSupportDefect (analysisValue Rows.loP x)
          (scalarPairLength (analysisValue Rows.loP x) d.root •
            largePairReference d.root (scalarReferenceC (analysisValue Rows.loP x) d.root)) (n • v) *
          ((n * (v 1 - d.root * v 0)) ^ 2 + (n * (v 2 - d.root * v 0)) ^ 2) := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (17 / 4 : ℝ) := by rw [lower_row_exponent x]; linarith only [hx.2]
  have hrcap : d.root < (3 / 20 : ℝ) := by
    linarith only [d.root_upper, (lower_row_bracket_domain hx).2.2]
  have hC := scalarPairReference_positive (p := analysisValue Rows.loP x) d.root_pos.le
  have hC1 := (scalarCPower_le_referenceC (show 2 ≤ analysisValue Rows.loP x by
    linarith only [hpL]) d.root_pos.le hrcap.le).2
  have hP := scalarPairLength_positive (p := analysisValue Rows.loP x) d.root_pos.le
  have hparams := lower_main_row_parameters_positive hx
  have hsmall := lower_trial_small_pair_coefficient hx d
  have hQ := lower_trial_large_pair_at_q hx d
  have hV := lower_trial_large_pair_at_v hx d
  have hpay := pair_payment_scale hC hC1 hP hparams.1.le hparams.2.1 hsmall hQ hV
  have hdomain := (lower_row_small_pair_domain hx d.root_pos.le d.root_upper.le).1.reference
  have hguards := lower_trial_large_pair_guards hx d
  have hR := lower_trial_pair_reverse_q_positive hx d
  have hs := scalar_unit_pair_product hpL hpU d.root_pos hrcap
    (by norm_num : (17 / 25 : ℝ) ≤ 17 / 25) (by norm_num : (17 / 25 : ℝ) ≤ 7 / 10)
    hdomain hpay.1 hpay.2 hR hguards.distance hguards.power hguards.log n hn v hv hhead hTV
  rw [scalarPair_energy_coefficient d.root_pos.le hrcap.le hparams.2.1] at hs
  exact hs

theorem upper_trial_unit_pair_product {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (n : ℝ) (hn : 0 < n) (v : Fin 3 → ℝ) (hv : powerSum (analysisValue Rows.upP x) v = 1)
    (hhead : 0 < v 0) (hTV : pairOffNorm (analysisValue Rows.upP x) v ≤ (17 / 25)) :
    normSupportDefect (analysisValue Rows.upP x) (n • v)
        (scalarPairLength (analysisValue Rows.upP x) d.root •
          largePairReference d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)) ^ 2 ≤
      (4 * scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x) *
        (1 / (2 * (scalarReferenceU (analysisValue Rows.upP x) d.root * analysisValue MainRows.upZ x)))) *
        normSupportDefect (analysisValue Rows.upP x)
          (scalarPairLength (analysisValue Rows.upP x) d.root •
            largePairReference d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)) (n • v) *
          ((n * (v 1 - d.root * v 0)) ^ 2 + (n * (v 2 - d.root * v 0)) ^ 2) := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by rw [upper_row_exponent x]; linarith only [hx.2]
  have hrcap : d.root < (3 / 20 : ℝ) := by
    linarith only [d.root_upper, (upper_row_bracket_domain hx).2.2]
  have hC := scalarPairReference_positive (p := analysisValue Rows.upP x) d.root_pos.le
  have hC1 := (scalarCPower_le_referenceC (show 2 ≤ analysisValue Rows.upP x by
    linarith only [hpL]) d.root_pos.le hrcap.le).2
  have hP := scalarPairLength_positive (p := analysisValue Rows.upP x) d.root_pos.le
  have hparams := upper_main_row_parameters_positive hx
  have hsmall := upper_trial_small_pair_coefficient hx d
  have hQ := upper_trial_large_pair_at_q hx d
  have hV := upper_trial_large_pair_at_v hx d
  have hpay := pair_payment_scale hC hC1 hP hparams.1.le hparams.2.1 hsmall hQ hV
  have hdomain := (upper_row_small_pair_domain hx d.root_pos.le d.root_upper.le).1.reference
  have hguards := upper_trial_large_pair_guards hx d
  have hR := upper_trial_pair_reverse_q_positive hx d
  have hs := scalar_unit_pair_product hpL hpU d.root_pos hrcap
    (by norm_num : (17 / 25 : ℝ) ≤ 17 / 25) (by norm_num : (17 / 25 : ℝ) ≤ 7 / 10)
    hdomain hpay.1 hpay.2 hR hguards.distance hguards.power hguards.log n hn v hv hhead hTV
  rw [scalarPair_energy_coefficient d.root_pos.le hrcap.le hparams.2.1] at hs
  exact hs

theorem upper_trial_unit_pair_product_at_seventy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxA : (8 / 25 : ℝ) ≤ x)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (n : ℝ) (hn : 0 < n) (v : Fin 3 → ℝ) (hv : powerSum (analysisValue Rows.upP x) v = 1)
    (hhead : 0 < v 0) (hTV : pairOffNorm (analysisValue Rows.upP x) v ≤ (7 / 10)) :
    normSupportDefect (analysisValue Rows.upP x) (n • v)
        (scalarPairLength (analysisValue Rows.upP x) d.root •
          largePairReference d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)) ^ 2 ≤
      (4 * scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x) *
        (1 / (2 * (scalarReferenceU (analysisValue Rows.upP x) d.root * analysisValue MainRows.upZ x)))) *
        normSupportDefect (analysisValue Rows.upP x)
          (scalarPairLength (analysisValue Rows.upP x) d.root •
            largePairReference d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)) (n • v) *
          ((n * (v 1 - d.root * v 0)) ^ 2 + (n * (v 2 - d.root * v 0)) ^ 2) := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by rw [upper_row_exponent x]; linarith only [hx.2]
  have hrcap : d.root < (3 / 20 : ℝ) := by
    linarith only [d.root_upper, (upper_row_bracket_domain hx).2.2]
  have hC := scalarPairReference_positive (p := analysisValue Rows.upP x) d.root_pos.le
  have hC1 := (scalarCPower_le_referenceC (show 2 ≤ analysisValue Rows.upP x by
    linarith only [hpL]) d.root_pos.le hrcap.le).2
  have hP := scalarPairLength_positive (p := analysisValue Rows.upP x) d.root_pos.le
  have hparams := upper_main_row_parameters_positive hx
  have hsmall := upper_trial_small_pair_coefficient hx d
  have hQ := upper_trial_large_pair_at_q hx d
  have hV := upper_trial_large_pair_at_a hx hxA d
  have hpay := pair_payment_scale hC hC1 hP hparams.1.le hparams.2.1 hsmall hQ hV
  have hdomain := (upper_row_small_pair_domain hx d.root_pos.le d.root_upper.le).1.reference
  have hguards := upper_trial_large_pair_guards hx d
  have hR := upper_trial_pair_reverse_q_positive hx d
  have hs := scalar_unit_pair_product hpL hpU d.root_pos hrcap
    (by norm_num : (17 / 25 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 7 / 10)
    hdomain hpay.1 hpay.2 hR hguards.distance hguards.power hguards.log n hn v hv hhead hTV
  rw [scalarPair_energy_coefficient d.root_pos.le hrcap.le hparams.2.1] at hs
  exact hs

end HlawkaSchatten.AboveExponent.Uniform
