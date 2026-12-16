/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.UpperSmallPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointPowerEnclosures
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointNormCorrection
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ProposalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowSignBindings
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDeltaBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ExponentDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.BracketExistence
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.BracketGuard

/-! The entire closed upper row selects one bracketed root and supplies both jet identities on it. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

private theorem upper_row_above_critical {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    criticalExponent < analysisValue Rows.upP x := by
  have h := criticalExponent_mem_drift_interval.2
  rw [upper_row_exponent x]
  linarith only [h, hx.1]

private theorem upper_row_RH_cap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    analysisValue MainRows.upRH x < 3 / 500 := by
  have h := Certificates.Main.UpPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  linarith only [h]

theorem upper_row_phi_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < scalarTrialPhi (analysisValue Rows.upP x) (analysisValue Rows.upB x) := by
  let p := analysisValue Rows.upP x
  let b := analysisValue Rows.upB x
  have hp := upper_row_above_critical hx
  have hpL : (27 / 10 : ℝ) ≤ p := (uniform_actual_exponent_lower hp).2.le
  have hpU : p ≤ (17 / 4 : ℝ) := by
    dsimp only [p]
    rw [upper_row_exponent x]
    linarith only [hx.2]
  have hb0 : 0 < b := (upper_row_bracket_domain hx).1
  have hbcap : b < (33 / 250 : ℝ) := (upper_row_order_and_cap hx).2
  have hb15 : b ≤ (3 / 20 : ℝ) := by linarith only [hbcap]
  have hd := uniform_actual_delta_bounds hp hpU
  have hDelta := upper_row_delta_enclosure hx
  have hR := upper_row_small_power_bounds hx (upper_row_order_and_cap hx).1.le le_rfl
  have hRh0 : 0 ≤ analysisValue MainRows.upRH x :=
    (Real.rpow_nonneg hb0.le (p - 1)).trans hR.2.1
  have hRh1 : analysisValue MainRows.upRH x ≤ 1 := by linarith only [upper_row_RH_cap hx]
  have hE := upper_row_endpoint_power_enclosures hx
  have hTlo : analysisValue MainRows.upTLo x ≤ scalarTrialT p b := hE.t_lower
  have hTu : scalarTrialT p b ≤ analysisValue MainRows.upTU x := hE.t_upper
  have hT0 : 0 ≤ scalarTrialT p b :=
    (scalarTrial_unit_bounds (show 1 < p by linarith only [hpL]) hb0.le hb15).1.le
  have hTu0 : 0 ≤ analysisValue MainRows.upTU x := hT0.trans hTu
  have hW : scalarTrialW p b ≤ analysisValue MainRows.upWPlus x := by
    rw [(upper_row_norm_corrections x).1]
    simpa only [scalarTrialParameter, b, MainRows.upTLo] using
      scalarTrial_W_endpoint_upper hpL hpU hb0.le hb15
      (upper_row_T_proposals_positive hx).1.le hTlo hTu hE.w_upper
  have hPaid := upper_row_plus_paid hx
  have hW1 : analysisValue MainRows.upWPlus x < 1 := scalarPhi_plus_norm_upper hbcap.le
    hRh0 hRh1 hTu0 (hDelta.1.trans_lt hd.2) hPaid
  exact scalarTrialPhi_positive hpL hpU hb0.le hbcap.le hR.2.2.1.le hd.1.le hd.2.le
    hTu hR.2.1 hRh1 hW hW1.le hDelta.1 hPaid

theorem upper_row_phi_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scalarTrialPhi (analysisValue Rows.upP x) (max 0 (analysisValue Rows.upL x)) < 0 := by
  let p := analysisValue Rows.upP x
  let lower := analysisValue Rows.upL x
  have hp := upper_row_above_critical hx
  have hl0 : 0 < lower := (upper_row_bracket_domain hx).2.1
  rw [max_eq_right hl0.le]
  have hpL : (27 / 10 : ℝ) ≤ p := (uniform_actual_exponent_lower hp).2.le
  have hpU : p ≤ (17 / 4 : ℝ) := by
    dsimp only [p]
    rw [upper_row_exponent x]
    linarith only [hx.2]
  have hlb : lower ≤ analysisValue Rows.upB x := by
    dsimp only [lower]
    linarith only [upper_row_width x]
  have hlcap : lower ≤ (33 / 250 : ℝ) := hlb.trans (upper_row_order_and_cap hx).2.le
  have hl15 : lower ≤ (3 / 20 : ℝ) := by linarith only [hlcap]
  have hd := uniform_actual_delta_bounds hp hpU
  have hDelta := upper_row_delta_enclosure hx
  have hR := upper_row_small_power_bounds hx (show max 0 lower ≤ lower by rw [max_eq_right hl0.le]) hlb
  have hE := upper_row_endpoint_power_enclosures hx
  have hTd : analysisValue MainRows.upTD x ≤ scalarTrialT p lower := hE.t_high_lower
  have hTh : scalarTrialT p lower ≤ analysisValue MainRows.upTHi x := hE.t_high_upper
  have hW : analysisValue MainRows.upWMinus x ≤ scalarTrialW p lower := by
    rw [(upper_row_norm_corrections x).2]
    simpa only [scalarTrialParameter, lower] using
      scalarTrial_W_endpoint_lower hpL hpU hl0.le hl15
      hTd hTh hE.w_high_lower
  have hW1 : scalarTrialW p lower ≤ 1 :=
    (scalarTrial_unit_bounds (show 1 < p by linarith only [hpL]) hl0.le hl15).2.2.2.2.2
  exact scalarTrialPhi_negative hpL hpU hl0.le hlcap hR.2.2.1.le hd.1.le hd.2.le
    (upper_row_T_proposals_positive hx).2.le hTd hR.1 hW hW1 hDelta.2 (upper_row_minus_paid hx)

theorem upper_row_trial {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Nonempty (BracketedTrial (analysisValue Rows.upP x)
      (analysisValue Rows.upL x) (analysisValue Rows.upB x)) := by
  have hp := upper_row_above_critical hx
  have h := upper_row_order_and_cap hx
  exact nonempty_bracketedTrial_of_signs (uniform_actual_exponent_lower hp).2.le h.1 h.2
    (upper_row_phi_left hx) (upper_row_phi_right hx)

end HlawkaSchatten.AboveExponent.Uniform
