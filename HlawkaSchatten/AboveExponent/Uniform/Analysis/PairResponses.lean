/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairPowerBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairPointBounds
public import HlawkaSchatten.AboveExponent.Comparison.LargePairKernelFunction

/-! The endpoint responses retain the actual joint reference and a possibly negative lower R proposal. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem pair_forward_response_upper {p r T C0 b Rl B : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (hrb : r ≤ b) (hT : 0 ≤ T)
    (hB : B ≤ largePairB p T) (hB0 : 0 ≤ largePairB p T) (hB1 : largePairB p T ≤ 1)
    (hgamma : 0 ≤ scalarTrialGamma p)
    (hC0 : C0 ≤ scalarCPower p r)
    (hLoss : 1 - scalarCPower p r ≤ 2 * scalarTrialGamma p * r * scalarTrialR p r)
    (hRl : Rl ≤ scalarTrialR p r) (hmargin : 0 ≤ C0 * T - 2 * scalarTrialGamma p * b) :
    1 - scalarCPower p r * (largePairB p T + scalarTrialR p r * T) ≤
      1 - B - (C0 * T - 2 * scalarTrialGamma p * b) * Rl := by
  have hR0 : 0 ≤ scalarTrialR p r := Real.rpow_nonneg hr _
  have hLoss0 : 0 ≤ 2 * scalarTrialGamma p * r * scalarTrialR p r := by positivity
  have hLossB := mul_le_mul hLoss hB1 hB0 hLoss0
  have hcoef := mul_le_mul_of_nonneg_right hC0 (mul_nonneg hR0 hT)
  have hroot := mul_le_mul_of_nonneg_right hrb (mul_nonneg (by positivity : 0 ≤ 2 * scalarTrialGamma p) hR0)
  have hlow := mul_le_mul_of_nonneg_left hRl hmargin
  nlinarith only [hB, hLossB, hcoef, hroot, hlow]

theorem pair_reverse_response_lower {p r T L U B kh : ℝ}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (hT : 0 < T) (hT1 : T < 1) (hpoint : PairPointEnclosures p T L U B)
    (hk : (2 : ℝ) ^ (1 / p) ≤ kh) {b : ℝ} (hrb : r ≤ b) :
    (B - 1 + L) * T - kh * b * U * B ≤
      (1 - scalarReferenceC p r * largePairB p T ^ (p - 1) -
        (2 : ℝ) ^ (1 / p) * r * scalarReferenceC p r * T ^ (p - 1)) * (T * B) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hbactual := largePairB_pos hp0 hT hT1
  have hC := scalarCPower_le_referenceC hp hr hr15
  have hC0 : 0 < scalarReferenceC p r :=
    Real.rpow_pos_of_pos (by dsimp only [scalarPairBase]; positivity) _
  have hTp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have hL0 : 0 ≤ 1 - L := by linarith only [hpoint.power_lower, hTp]
  have hBp : largePairB p T ^ (p - 1) = (1 - T ^ p) / largePairB p T := by
    apply (eq_div_iff hbactual.ne').mpr
    rw [← Real.rpow_add_one hbactual.ne', sub_add_cancel, largePairB_rpow hp0 hT hT1]
  have hBpred : largePairB p T ^ (p - 1) ≤ (1 - L) / B := by
    rw [hBp]
    exact (div_le_div_of_nonneg_right (sub_le_sub_left hpoint.power_lower 1) hbactual.le).trans
      (div_le_div_of_nonneg_left hL0 hpoint.base_positive hpoint.base_lower)
  have hCb := mul_le_mul hC.2 hBpred (Real.rpow_nonneg hbactual.le _) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [one_mul] at hCb
  have hTpred : T ^ (p - 1) ≤ U / T := by
    have he : T ^ (p - 1) = T ^ p / T := by
      apply (eq_div_iff hT.ne').mpr
      rw [← Real.rpow_add_one hT.ne', sub_add_cancel]
    rw [he]
    exact div_le_div_of_nonneg_right hpoint.power_upper hT.le
  have hk0 : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hkh0 : 0 ≤ kh := hk0.le.trans hk
  have hb0 : 0 ≤ b := hr.trans hrb
  have hkr := mul_le_mul hk hrb hr hkh0
  have hkrC : (2 : ℝ) ^ (1 / p) * r * scalarReferenceC p r ≤ kh * b := by
    have h := mul_le_mul hkr hC.2 hC0.le (mul_nonneg hkh0 hb0)
    simpa only [mul_one] using h
  have hlast := mul_le_mul hkrC hTpred (Real.rpow_nonneg hT.le _) (mul_nonneg hkh0 hb0)
  have hraw : 1 - scalarReferenceC p r * largePairB p T ^ (p - 1) -
      (2 : ℝ) ^ (1 / p) * r * scalarReferenceC p r * T ^ (p - 1) ≥
        1 - (1 - L) / B - (kh * b) * (U / T) := by
    linarith only [hCb, hlast]
  have hscaled := mul_le_mul_of_nonneg_right hraw (mul_pos hT hpoint.base_positive).le
  have he : (1 - (1 - L) / B - (kh * b) * (U / T)) * (T * B) =
      (B - 1 + L) * T - kh * b * U * B := by
    field_simp [hT.ne', hpoint.base_positive.ne']
    <;> ring
  rw [he] at hscaled
  exact hscaled

end HlawkaSchatten.AboveExponent.Uniform
