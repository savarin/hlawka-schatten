/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SmallPairPower
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SmallPairDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.BracketedTrial
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SmallPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.UpperSmallPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairReference
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowParameterBindings
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBase
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQBeta
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSmallR
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSmallJ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallR
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallJ

/-! Both literal rows pay the original small-pair coefficient, with no uncomputed scalar guard. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

noncomputable def lowerSmallJBound (p b baseUpper : ℝ) : ℝ :=
  (p - 1) / 2 * baseUpper * (1 + (p - 2) * ((2 * b + 61 / 200) / (39 / 100) - 1))
noncomputable def upperSmallJBound (p rb qUpper : ℝ) : ℝ :=
  (p - 1) / 6 * (2 * rb + qUpper)

theorem lower_trial_small_pair_coefficient {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    scalarReferenceC (analysisValue Rows.loP x) d.root *
      smallPairCoefficient (analysisValue Rows.loP x) d.root
        (scalarReferenceC (analysisValue Rows.loP x) d.root) (3 / 10) ≤
      4 * analysisValue MainRows.loV x / analysisValue MainRows.loZ x := by
  have hp : 2 < analysisValue Rows.loP x := by
    rw [lower_row_exponent x]
    linarith only [hx.1]
  have hp0 : 0 < analysisValue Rows.loP x := by linarith only [hp]
  have hpoint := lower_row_pair_q_enclosures hx
  have hdomain := lower_row_small_pair_domain hx d.root_pos.le d.root_upper.le
  have hbeta := (lower_row_small_power_bounds hx d.lower_root.le d.root_upper.le).2.2.2
  have hparams := lower_main_row_parameters_positive hx
  have hR := Certificates.Main.LoSmallR.positive hx
  have hJ := Certificates.Main.LoSmallJ.positive hx
  simp only [mainCoefficients, Rows.loS, Rows.loBeta, analysisValue_subtract, analysisValue_add,
    analysisValue_multiply, analysisValue_scale, value_singleton] at hR hJ
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hR hJ
  have hRpaid : analysisValue MainRows.loZ x * 1 *
      ((7 / 4 : ℝ) * (analysisValue Rows.loP x - 1) ^ 2 * analysisValue MainRows.loRB x /
        analysisValue Rows.loP x) <
      4 * analysisValue MainRows.loV x * (1 - analysisValue MainRows.loQHi x) ^ 2 := by
    rw [show analysisValue MainRows.loZ x * 1 *
      ((7 / 4 : ℝ) * (analysisValue Rows.loP x - 1) ^ 2 * analysisValue MainRows.loRB x /
        analysisValue Rows.loP x) =
      (analysisValue MainRows.loZ x * 1 * (7 / 4 : ℝ) *
        (analysisValue Rows.loP x - 1) ^ 2 * analysisValue MainRows.loRB x) /
        analysisValue Rows.loP x by ring]
    apply (div_lt_iff₀ hp0).mpr
    nlinarith only [hR]
  have hJpaid : analysisValue MainRows.loZ x * 1 *
      (lowerSmallJBound (analysisValue Rows.loP x) (analysisValue Rows.loB x) (analysisValue (upperCoefficients .loBase) x)) < 4 * analysisValue MainRows.loV x * (1 - analysisValue MainRows.loQHi x) ^ 2 := by
    dsimp only [lowerSmallJBound]
    nlinarith only [hJ]
  have hp3 : analysisValue Rows.loP x ≤ 3 := by rw [lower_row_exponent x]; linarith only [hx.2]
  have hbase := Certificates.Power.LoBase.enclosure hx
  rw [authoredPower_value_eq .loBase x] at hbase
  have hbase' : (13 / 100 : ℝ) ^ (analysisValue Rows.loP x - 2) ≤
      analysisValue (upperCoefficients .loBase) x := by
    simpa only [upperCoefficients, analysisValue_scale, authoredPowerBase, authoredPowerExponent] using hbase.2
  have hJbound : smallPairJ (analysisValue Rows.loP x) d.root
      ((3 / 10 : ℝ) / largePairB (analysisValue Rows.loP x) (3 / 10)) ≤
      lowerSmallJBound (analysisValue Rows.loP x) (analysisValue Rows.loB x)
        (analysisValue (upperCoefficients .loBase) x) :=
    lower_smallPairJ_bound hp hp3 d.root_pos.le d.root_upper.le hdomain.1.q_positive hdomain.1.q_upper hbase'
  have hfactor : (if analysisValue Rows.loP x ≤ 17 / 5 then (1 : ℝ) else 17 / 14) ≤ 1 := by
    rw [if_pos (by linarith only [hp3])]
  exact small_pair_coefficient_payment hp d.root_pos.le (scalarPairReference_positive d.root_pos.le)
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
    hpoint.power_upper (by
      have h := hdomain.2
      change analysisValue (upperCoefficients .loQ) x < 1 / 25 at h
      linarith only [h]) (by norm_num : (0 : ℝ) ≤ 1)
    hfactor hbeta hJbound hparams.1.le hparams.2.1 hRpaid hJpaid

theorem upper_trial_small_pair_coefficient {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    scalarReferenceC (analysisValue Rows.upP x) d.root *
      smallPairCoefficient (analysisValue Rows.upP x) d.root
        (scalarReferenceC (analysisValue Rows.upP x) d.root) (3 / 10) ≤
      4 * analysisValue MainRows.upV x / analysisValue MainRows.upZ x := by
  have hp : 2 < analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp]
  have hpoint := upper_row_pair_q_enclosures hx
  have hdomain := upper_row_small_pair_domain hx d.root_pos.le d.root_upper.le
  have hbeta := (upper_row_small_power_bounds hx d.lower_root.le d.root_upper.le).2.2.2
  have hparams := upper_main_row_parameters_positive hx
  have hR := Certificates.Main.UpSmallR.positive hx
  have hJ := Certificates.Main.UpSmallJ.positive hx
  simp only [mainCoefficients, Rows.upS, Rows.upBeta, analysisValue_subtract, analysisValue_add,
    analysisValue_multiply, analysisValue_scale, value_singleton] at hR hJ
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hR hJ
  have hRpaid : analysisValue MainRows.upZ x * (17 / 14) *
      ((7 / 4 : ℝ) * (analysisValue Rows.upP x - 1) ^ 2 * analysisValue MainRows.upRB x /
        analysisValue Rows.upP x) <
      4 * analysisValue MainRows.upV x * (1 - analysisValue MainRows.upQHi x) ^ 2 := by
    rw [show analysisValue MainRows.upZ x * (17 / 14) *
      ((7 / 4 : ℝ) * (analysisValue Rows.upP x - 1) ^ 2 * analysisValue MainRows.upRB x /
        analysisValue Rows.upP x) =
      (analysisValue MainRows.upZ x * (17 / 14) * (7 / 4 : ℝ) *
        (analysisValue Rows.upP x - 1) ^ 2 * analysisValue MainRows.upRB x) /
        analysisValue Rows.upP x by ring]
    apply (div_lt_iff₀ hp0).mpr
    nlinarith only [hR]
  have hJpaid : analysisValue MainRows.upZ x * (17 / 14) *
      (upperSmallJBound (analysisValue Rows.upP x) (analysisValue MainRows.upRB x) (analysisValue (upperCoefficients .upQBeta) x)) < 4 * analysisValue MainRows.upV x * (1 - analysisValue MainRows.upQHi x) ^ 2 := by
    dsimp only [upperSmallJBound]
    nlinarith only [hJ]
  have hp3 : 3 ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hq := Certificates.Power.UpQBeta.enclosure hx
  rw [authoredPower_value_eq .upQBeta x] at hq
  have hq' : (61 / 200 : ℝ) ^ (analysisValue Rows.upP x - 2) ≤
      analysisValue (upperCoefficients .upQBeta) x := by
    simpa only [upperCoefficients, analysisValue_scale, authoredPowerBase, authoredPowerExponent] using hq.2
  have hqcap := (Real.rpow_le_rpow hdomain.1.q_positive.le hdomain.1.q_upper
    (show 0 ≤ analysisValue Rows.upP x - 2 by linarith only [hp3])).trans hq'
  have hJbound : smallPairJ (analysisValue Rows.upP x) d.root
      ((3 / 10 : ℝ) / largePairB (analysisValue Rows.upP x) (3 / 10)) ≤
      upperSmallJBound (analysisValue Rows.upP x) (analysisValue MainRows.upRB x)
        (analysisValue (upperCoefficients .upQBeta) x) := upper_smallPairJ_bound hp3 hbeta hqcap
  have hfactor : (if analysisValue Rows.upP x ≤ 17 / 5 then (1 : ℝ) else 17 / 14) ≤ 17 / 14 := by
    split_ifs <;> norm_num
  exact small_pair_coefficient_payment hp d.root_pos.le (scalarPairReference_positive d.root_pos.le)
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
    hpoint.power_upper (by
      have h := hdomain.2
      change analysisValue (upperCoefficients .upQ) x < 1 / 25 at h
      linarith only [h]) (by norm_num : (0 : ℝ) ≤ 17 / 14)
    hfactor hbeta hJbound hparams.1.le hparams.2.1 hRpaid hJpaid

end HlawkaSchatten.AboveExponent.Uniform
