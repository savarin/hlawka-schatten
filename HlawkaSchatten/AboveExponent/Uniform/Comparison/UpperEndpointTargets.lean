/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperEndpointFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperRegimes
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpD
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpO
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpDmin

/-! Both endpoint-one reference lower coordinates are paid for every scalar in the same bracket. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem upper_row_endpoint_targets {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.upL x) ≤ r) (hrU : r ≤ analysisValue Rows.upB x) :
    59 / 100 < analysisValue MainRows.upD0 x ∧
      59 / 100 ≤ analysisValue MainRows.upO0 x ∧
      analysisValue MainRows.upD0 x ≤ scalarTrialParameter r * scalarReferenceU (analysisValue Rows.upP x) r ∧
      analysisValue MainRows.upO0 x ≤ scalarReferenceU (analysisValue Rows.upP x) r ∧
      scalarReferenceU (analysisValue Rows.upP x) r ≤ 1 ∧
      scalarTrialParameter r * scalarReferenceU (analysisValue Rows.upP x) r ≤ 1 := by
  have hp3 := (upper_row_input_weight_bounds hx).1
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp3]
  have href := upper_row_reference_bounds hx hrL hrU
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.upL x)).trans hrL
  have hr15 : r ≤ 3 / 20 := by linarith only [hrU, (upper_row_bracket_domain hx).2.2]
  have hpos := scalarTrial_positive (p := analysisValue Rows.upP x) hr0 hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) r := Real.rpow_pos_of_pos hpos.2.1 _
  have hchi : 0 < analysisValue MainRows.upThreeHi x := by
    have hY : 0 < scalarInputBase (analysisValue Rows.upP x) r / 3 := div_pos hpos.2.1 (by norm_num)
    have hYH : 0 < analysisValue MainRows.upYH x := hY.trans_le href.y_upper
    have h := Certificates.Power.UpThree.enclosure hx
    rw [authoredPower_value_eq .upThree x] at h
    have hlo : (3 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upThreeHi x := by
      simpa only [MainRows.upThreeHi, upperCoefficients, analysisValue_scale,
        authoredPowerBase, authoredPowerExponent] using h.2
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).trans_le hlo
  have hYH : 0 < analysisValue MainRows.upYH x :=
    (div_pos hpos.2.1 (by norm_num : (0 : ℝ) < 3)).trans_le href.y_upper
  have hden := mul_pos hchi hYH
  have htl : 0 ≤ analysisValue Rows.upTL x := by
    rw [(upper_row_parameter_bounds x).1]
    linarith only [(upper_row_bracket_domain hx).2.2]
  have ht := (scalarTrial_parameter_bracket hrL hrU).1
  rw [← (upper_row_parameter_bounds x).1] at ht
  have hfml := upper_row_endpoint_guard_formulas x
  have hd := Certificates.Main.UpD.positive hx
  have ho := Certificates.Main.UpO.positive hx
  have hdmin := Certificates.Main.UpDmin.positive hx
  rw [hfml.1] at hd
  rw [hfml.2.1] at ho
  rw [hfml.2.2.1] at hdmin
  have hd' : analysisValue MainRows.upD0 x ≤
      (analysisValue Rows.upTL x * analysisValue MainRows.upWLo x) /
        (analysisValue MainRows.upThreeHi x * analysisValue MainRows.upYH x) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hd]
  have hdlower : analysisValue MainRows.upD0 x ≤
      scalarTrialParameter r * scalarReferenceU (analysisValue Rows.upP x) r := by
    calc
      _ ≤ _ := hd'
      _ = analysisValue Rows.upTL x *
          (analysisValue MainRows.upWLo x / (analysisValue MainRows.upThreeHi x * analysisValue MainRows.upYH x)) := by ring
      _ ≤ analysisValue Rows.upTL x * scalarReferenceU (analysisValue Rows.upP x) r :=
        mul_le_mul_of_nonneg_left href.u_lower htl
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hu.le
  have holower : analysisValue MainRows.upO0 x ≤ scalarReferenceU (analysisValue Rows.upP x) r := by
    apply le_trans _ href.u_lower
    apply (le_div_iff₀ hden).mpr
    nlinarith only [ho]
  have ho59 : 59 / 100 ≤ analysisValue MainRows.upO0 x := by
    rw [hfml.2.2.2]
    linarith only [hp3]
  have hu1 : scalarReferenceU (analysisValue Rows.upP x) r ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · dsimp only [scalarInputBase]
      have hpower := Real.rpow_nonneg hpos.1.le (analysisValue Rows.upP x)
      linarith only [hpower]
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp0.le
  have ht1 : scalarTrialParameter r ≤ 1 := by dsimp only [scalarTrialParameter]; linarith only [hr0]
  have htu1 : scalarTrialParameter r * scalarReferenceU (analysisValue Rows.upP x) r ≤ 1 := by
    calc
      _ ≤ 1 * scalarReferenceU (analysisValue Rows.upP x) r := mul_le_mul_of_nonneg_right ht1 hu.le
      _ ≤ _ := by simpa only [one_mul] using hu1
  exact ⟨by linarith only [hdmin], ho59, hdlower, holower, hu1, htu1⟩

end HlawkaSchatten.AboveExponent.Uniform
