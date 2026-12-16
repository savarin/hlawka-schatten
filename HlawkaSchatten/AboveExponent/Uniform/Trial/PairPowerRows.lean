/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairPointBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PowerExpressions
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ProposalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpA
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBA

/-! All five literal pair endpoints retain their actual same-row powers and complementary bases. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_row_pair_q_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    PairPointEnclosures (analysisValue Rows.loP x) (3 / 10)
      (analysisValue (lowerCoefficients .loQ) x) (analysisValue (upperCoefficients .loQ) x)
      (analysisValue (lowerCoefficients .loBQ) x) := by
  have hp : 1 ≤ analysisValue Rows.loP x := by
    rw [lower_row_exponent x]
    linarith only [hx.1]
  have hqp := Certificates.Power.LoQ.enclosure hx
  rw [authoredPower_value_eq .loQ x] at hqp
  have hqp' : analysisValue (lowerCoefficients .loQ) x ≤ (3 / 10 : ℝ) ^ analysisValue Rows.loP x ∧
      (3 / 10 : ℝ) ^ analysisValue Rows.loP x ≤ analysisValue (upperCoefficients .loQ) x := by
    simpa only [lowerCoefficients, upperCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hqp
  have hbase := Certificates.Power.LoBQ.base_lower x hx
  have hbasePos : (0 : ℝ) < (Data.Powers.LoBQ.data.base.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr Certificates.Power.LoBQ.checks.base.lower_pos
  have hbase0 := hbasePos.trans_le hbase
  change 0 < analysisValue (baseCoefficients .loBQ) x at hbase0
  rw [(authoredPower_bindings .loBQ x).1] at hbase0
  have hU1 : analysisValue (upperCoefficients .loQ) x < 1 := by
    change 0 < 1 - analysisValue (upperCoefficients .loQ) x at hbase0
    linarith only [hbase0]
  have hB := Certificates.Power.LoBQ.enclosure hx
  rw [authoredPower_value_eq .loBQ x] at hB
  have hB' : analysisValue (lowerCoefficients .loBQ) x ≤
      (1 - analysisValue (upperCoefficients .loQ) x) ^ (1 / analysisValue Rows.loP x) := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hB.1
  have hBp := (powerProposal_positive Data.Powers.LoBQ.data Certificates.Power.LoBQ.checks
    Certificates.Power.LoBQ.approximation_lower hx).1
  change 0 < (1 - (errorConstant .loBQ : ℝ)) *
    analysisValue (approximationCoefficients .loBQ) x at hBp
  have hBp' : 0 < analysisValue (lowerCoefficients .loBQ) x := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hBp
  exact pair_point_enclosures hp (by norm_num : (0 : ℝ) < 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 1) hqp'.1 hqp'.2 hU1 hBp' hB'

theorem lower_row_pair_v_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    PairPointEnclosures (analysisValue Rows.loP x) (17 / 25)
      (analysisValue (lowerCoefficients .loV) x) (analysisValue (upperCoefficients .loV) x)
      (analysisValue (lowerCoefficients .loBV) x) := by
  have hp : 1 ≤ analysisValue Rows.loP x := by
    rw [lower_row_exponent x]
    linarith only [hx.1]
  have hqp := Certificates.Power.LoV.enclosure hx
  rw [authoredPower_value_eq .loV x] at hqp
  have hqp' : analysisValue (lowerCoefficients .loV) x ≤ (17 / 25 : ℝ) ^ analysisValue Rows.loP x ∧
      (17 / 25 : ℝ) ^ analysisValue Rows.loP x ≤ analysisValue (upperCoefficients .loV) x := by
    simpa only [lowerCoefficients, upperCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hqp
  have hbase := Certificates.Power.LoBV.base_lower x hx
  have hbasePos : (0 : ℝ) < (Data.Powers.LoBV.data.base.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr Certificates.Power.LoBV.checks.base.lower_pos
  have hbase0 := hbasePos.trans_le hbase
  change 0 < analysisValue (baseCoefficients .loBV) x at hbase0
  rw [(authoredPower_bindings .loBV x).1] at hbase0
  have hU1 : analysisValue (upperCoefficients .loV) x < 1 := by
    change 0 < 1 - analysisValue (upperCoefficients .loV) x at hbase0
    linarith only [hbase0]
  have hB := Certificates.Power.LoBV.enclosure hx
  rw [authoredPower_value_eq .loBV x] at hB
  have hB' : analysisValue (lowerCoefficients .loBV) x ≤
      (1 - analysisValue (upperCoefficients .loV) x) ^ (1 / analysisValue Rows.loP x) := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hB.1
  have hBp := (powerProposal_positive Data.Powers.LoBV.data Certificates.Power.LoBV.checks
    Certificates.Power.LoBV.approximation_lower hx).1
  change 0 < (1 - (errorConstant .loBV : ℝ)) *
    analysisValue (approximationCoefficients .loBV) x at hBp
  have hBp' : 0 < analysisValue (lowerCoefficients .loBV) x := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hBp
  exact pair_point_enclosures hp (by norm_num : (0 : ℝ) < 17 / 25)
    (by norm_num : (17 / 25 : ℝ) < 1) hqp'.1 hqp'.2 hU1 hBp' hB'

theorem upper_row_pair_q_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    PairPointEnclosures (analysisValue Rows.upP x) (3 / 10)
      (analysisValue (lowerCoefficients .upQ) x) (analysisValue (upperCoefficients .upQ) x)
      (analysisValue (lowerCoefficients .upBQ) x) := by
  have hp : 1 ≤ analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hqp := Certificates.Power.UpQ.enclosure hx
  rw [authoredPower_value_eq .upQ x] at hqp
  have hqp' : analysisValue (lowerCoefficients .upQ) x ≤ (3 / 10 : ℝ) ^ analysisValue Rows.upP x ∧
      (3 / 10 : ℝ) ^ analysisValue Rows.upP x ≤ analysisValue (upperCoefficients .upQ) x := by
    simpa only [lowerCoefficients, upperCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hqp
  have hbase := Certificates.Power.UpBQ.base_lower x hx
  have hbasePos : (0 : ℝ) < (Data.Powers.UpBQ.data.base.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr Certificates.Power.UpBQ.checks.base.lower_pos
  have hbase0 := hbasePos.trans_le hbase
  change 0 < analysisValue (baseCoefficients .upBQ) x at hbase0
  rw [(authoredPower_bindings .upBQ x).1] at hbase0
  have hU1 : analysisValue (upperCoefficients .upQ) x < 1 := by
    change 0 < 1 - analysisValue (upperCoefficients .upQ) x at hbase0
    linarith only [hbase0]
  have hB := Certificates.Power.UpBQ.enclosure hx
  rw [authoredPower_value_eq .upBQ x] at hB
  have hB' : analysisValue (lowerCoefficients .upBQ) x ≤
      (1 - analysisValue (upperCoefficients .upQ) x) ^ (1 / analysisValue Rows.upP x) := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hB.1
  have hBp := (powerProposal_positive Data.Powers.UpBQ.data Certificates.Power.UpBQ.checks
    Certificates.Power.UpBQ.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upBQ : ℝ)) *
    analysisValue (approximationCoefficients .upBQ) x at hBp
  have hBp' : 0 < analysisValue (lowerCoefficients .upBQ) x := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hBp
  exact pair_point_enclosures hp (by norm_num : (0 : ℝ) < 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 1) hqp'.1 hqp'.2 hU1 hBp' hB'

theorem upper_row_pair_v_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    PairPointEnclosures (analysisValue Rows.upP x) (17 / 25)
      (analysisValue (lowerCoefficients .upV) x) (analysisValue (upperCoefficients .upV) x)
      (analysisValue (lowerCoefficients .upBV) x) := by
  have hp : 1 ≤ analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hqp := Certificates.Power.UpV.enclosure hx
  rw [authoredPower_value_eq .upV x] at hqp
  have hqp' : analysisValue (lowerCoefficients .upV) x ≤ (17 / 25 : ℝ) ^ analysisValue Rows.upP x ∧
      (17 / 25 : ℝ) ^ analysisValue Rows.upP x ≤ analysisValue (upperCoefficients .upV) x := by
    simpa only [lowerCoefficients, upperCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hqp
  have hbase := Certificates.Power.UpBV.base_lower x hx
  have hbasePos : (0 : ℝ) < (Data.Powers.UpBV.data.base.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr Certificates.Power.UpBV.checks.base.lower_pos
  have hbase0 := hbasePos.trans_le hbase
  change 0 < analysisValue (baseCoefficients .upBV) x at hbase0
  rw [(authoredPower_bindings .upBV x).1] at hbase0
  have hU1 : analysisValue (upperCoefficients .upV) x < 1 := by
    change 0 < 1 - analysisValue (upperCoefficients .upV) x at hbase0
    linarith only [hbase0]
  have hB := Certificates.Power.UpBV.enclosure hx
  rw [authoredPower_value_eq .upBV x] at hB
  have hB' : analysisValue (lowerCoefficients .upBV) x ≤
      (1 - analysisValue (upperCoefficients .upV) x) ^ (1 / analysisValue Rows.upP x) := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hB.1
  have hBp := (powerProposal_positive Data.Powers.UpBV.data Certificates.Power.UpBV.checks
    Certificates.Power.UpBV.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upBV : ℝ)) *
    analysisValue (approximationCoefficients .upBV) x at hBp
  have hBp' : 0 < analysisValue (lowerCoefficients .upBV) x := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hBp
  exact pair_point_enclosures hp (by norm_num : (0 : ℝ) < 17 / 25)
    (by norm_num : (17 / 25 : ℝ) < 1) hqp'.1 hqp'.2 hU1 hBp' hB'

theorem upper_row_pair_a_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    PairPointEnclosures (analysisValue Rows.upP x) (7 / 10)
      (analysisValue (lowerCoefficients .upA) x) (analysisValue (upperCoefficients .upA) x)
      (analysisValue (lowerCoefficients .upBA) x) := by
  have hp : 1 ≤ analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hqp := Certificates.Power.UpA.enclosure hx
  rw [authoredPower_value_eq .upA x] at hqp
  have hqp' : analysisValue (lowerCoefficients .upA) x ≤ (7 / 10 : ℝ) ^ analysisValue Rows.upP x ∧
      (7 / 10 : ℝ) ^ analysisValue Rows.upP x ≤ analysisValue (upperCoefficients .upA) x := by
    simpa only [lowerCoefficients, upperCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hqp
  have hbase := Certificates.Power.UpBA.base_lower x hx
  have hbasePos : (0 : ℝ) < (Data.Powers.UpBA.data.base.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr Certificates.Power.UpBA.checks.base.lower_pos
  have hbase0 := hbasePos.trans_le hbase
  change 0 < analysisValue (baseCoefficients .upBA) x at hbase0
  rw [(authoredPower_bindings .upBA x).1] at hbase0
  have hU1 : analysisValue (upperCoefficients .upA) x < 1 := by
    change 0 < 1 - analysisValue (upperCoefficients .upA) x at hbase0
    linarith only [hbase0]
  have hB := Certificates.Power.UpBA.enclosure hx
  rw [authoredPower_value_eq .upBA x] at hB
  have hB' : analysisValue (lowerCoefficients .upBA) x ≤
      (1 - analysisValue (upperCoefficients .upA) x) ^ (1 / analysisValue Rows.upP x) := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hB.1
  have hBp := (powerProposal_positive Data.Powers.UpBA.data Certificates.Power.UpBA.checks
    Certificates.Power.UpBA.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upBA : ℝ)) *
    analysisValue (approximationCoefficients .upBA) x at hBp
  have hBp' : 0 < analysisValue (lowerCoefficients .upBA) x := by
    simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hBp
  exact pair_point_enclosures hp (by norm_num : (0 : ℝ) < 7 / 10)
    (by norm_num : (7 / 10 : ℝ) < 1) hqp'.1 hqp'.2 hU1 hBp' hB'

end HlawkaSchatten.AboveExponent.Uniform
