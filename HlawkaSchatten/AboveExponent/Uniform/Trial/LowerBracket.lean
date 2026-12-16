/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.SmallPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointPowerEnclosures
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointNormCorrection
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ProposalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowSignBindings
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDeltaBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ExponentDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.BracketExistence
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.BracketGuard

/-! The actual lower-row strict signs select one root, with no numerical caller premise. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

private theorem lower_row_RH_cap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    analysisValue MainRows.loRH x < 3 / 500 := by
  have h := Certificates.Main.LoPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  linarith only [h]

theorem lower_row_phi_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : criticalExponent < analysisValue Rows.loP x) :
    0 < scalarTrialPhi (analysisValue Rows.loP x) (analysisValue Rows.loB x) := by
  let p := analysisValue Rows.loP x
  let b := analysisValue Rows.loB x
  have hpL : (27 / 10 : ℝ) ≤ p := (uniform_actual_exponent_lower hp).2.le
  have hpU : p ≤ (17 / 4 : ℝ) := by
    dsimp only [p]
    rw [lower_row_exponent x]
    linarith only [hx.2]
  have hb0 : 0 < b := (lower_row_bracket_domain hx).1
  have hbcap : b < (33 / 250 : ℝ) := (lower_row_order_and_cap hx).2
  have hb15 : b ≤ (3 / 20 : ℝ) := by linarith only [hbcap]
  have hd := uniform_actual_delta_bounds hp hpU
  have hDelta := lower_row_delta_enclosure hx
  have hR := lower_row_small_power_bounds hx (lower_row_order_and_cap hx).1.le le_rfl
  have hRh0 : 0 ≤ analysisValue MainRows.loRH x :=
    (Real.rpow_nonneg hb0.le (p - 1)).trans hR.2.1
  have hRh1 : analysisValue MainRows.loRH x ≤ 1 := by linarith only [lower_row_RH_cap hx]
  have hE := lower_row_endpoint_power_enclosures hx
  have hTlo : analysisValue MainRows.loTLo x ≤ scalarTrialT p b := hE.t_lower
  have hTu : scalarTrialT p b ≤ analysisValue MainRows.loTU x := hE.t_upper
  have hT0 : 0 ≤ scalarTrialT p b :=
    (scalarTrial_unit_bounds (show 1 < p by linarith only [hpL]) hb0.le hb15).1.le
  have hTu0 : 0 ≤ analysisValue MainRows.loTU x := hT0.trans hTu
  have hW : scalarTrialW p b ≤ analysisValue MainRows.loWPlus x := by
    rw [(lower_row_norm_corrections x).1]
    simpa only [scalarTrialParameter, b, MainRows.loTLo] using scalarTrial_W_endpoint_upper hpL hpU hb0.le hb15
      (lower_row_T_proposals_positive hx).1.le hTlo hTu hE.w_upper
  have hPaid := lower_row_plus_paid hx
  have hW1 : analysisValue MainRows.loWPlus x < 1 := scalarPhi_plus_norm_upper hbcap.le
    hRh0 hRh1 hTu0 (hDelta.1.trans_lt hd.2) hPaid
  exact scalarTrialPhi_positive hpL hpU hb0.le hbcap.le hR.2.2.1.le hd.1.le hd.2.le
    hTu hR.2.1 hRh1 hW hW1.le hDelta.1 hPaid

theorem lower_row_phi_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : criticalExponent < analysisValue Rows.loP x) :
    scalarTrialPhi (analysisValue Rows.loP x) (max 0 (analysisValue Rows.loL x)) < 0 := by
  let p := analysisValue Rows.loP x
  let lower := analysisValue Rows.loL x
  change scalarTrialPhi p (max 0 lower) < 0
  by_cases hl : lower ≤ 0
  · simpa only [max_eq_left hl] using uniform_actual_phi_zero_negative hp
  have hl0 : 0 < lower := lt_of_not_ge hl
  rw [max_eq_right hl0.le]
  have hpL : (27 / 10 : ℝ) ≤ p := (uniform_actual_exponent_lower hp).2.le
  have hpU : p ≤ (17 / 4 : ℝ) := by
    dsimp only [p]
    rw [lower_row_exponent x]
    linarith only [hx.2]
  have hlb : lower ≤ analysisValue Rows.loB x := by
    dsimp only [lower]
    linarith only [lower_row_width x]
  have hlcap : lower ≤ (33 / 250 : ℝ) := hlb.trans (lower_row_order_and_cap hx).2.le
  have hl15 : lower ≤ (3 / 20 : ℝ) := by linarith only [hlcap]
  have hd := uniform_actual_delta_bounds hp hpU
  have hDelta := lower_row_delta_enclosure hx
  have hR := lower_row_small_power_bounds hx (show max 0 lower ≤ lower by rw [max_eq_right hl0.le]) hlb
  have hE := lower_row_endpoint_power_enclosures hx
  have hTd : analysisValue MainRows.loTD x ≤ scalarTrialT p lower := hE.t_high_lower
  have hTh : scalarTrialT p lower ≤ analysisValue MainRows.loTHi x := hE.t_high_upper
  have hW : analysisValue MainRows.loWMinus x ≤ scalarTrialW p lower := by
    rw [(lower_row_norm_corrections x).2]
    simpa only [scalarTrialParameter, lower] using scalarTrial_W_endpoint_lower hpL hpU hl0.le hl15
      hTd hTh hE.w_high_lower
  have hW1 : scalarTrialW p lower ≤ 1 :=
    (scalarTrial_unit_bounds (show 1 < p by linarith only [hpL]) hl0.le hl15).2.2.2.2.2
  exact scalarTrialPhi_negative hpL hpU hl0.le hlcap hR.2.2.1.le hd.1.le hd.2.le
    (lower_row_T_proposals_positive hx).2.le hTd hR.1 hW hW1 hDelta.2 (lower_row_minus_paid hx)

theorem lower_row_trial {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : criticalExponent < analysisValue Rows.loP x) :
    Nonempty (BracketedTrial (analysisValue Rows.loP x)
      (analysisValue Rows.loL x) (analysisValue Rows.loB x)) := by
  have h := lower_row_order_and_cap hx
  exact nonempty_bracketedTrial_of_signs (uniform_actual_exponent_lower hp).2.le h.1 h.2
    (lower_row_phi_left hx hp) (lower_row_phi_right hx hp)

end HlawkaSchatten.AboveExponent.Uniform
