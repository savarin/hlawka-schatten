/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBasicBounds
public import HlawkaSchatten.AboveExponent.Comparison.LargePairChart

/-! The original large-pair guards follow from the actual reference and cleared chart tests. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem pair_reference_power_guard {p r C : ℝ} (hp : 2 < p) (hr : 0 < r)
    (hrcap : r ≤ 33 / 250) (hC : (499 / 500 : ℝ) ≤ C) :
    2 * r ^ (p - 1) ≤ (2 : ℝ) ^ (1 / p) * C * (3 / 10 : ℝ) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 1 ≤ p - 1 := by linarith only [hp]
  have hratio : 0 < r / (3 / 10 : ℝ) := div_pos hr (by norm_num)
  have hratioU : r / (3 / 10 : ℝ) ≤ 11 / 25 := by nlinarith only [hrcap]
  have hratio1 : r / (3 / 10 : ℝ) ≤ 1 := hratioU.trans (by norm_num)
  have hpower := Real.rpow_le_rpow_of_exponent_ge hratio hratio1 hs
  rw [Real.rpow_one] at hpower
  have hscaled := mul_le_mul_of_nonneg_right (hpower.trans hratioU)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) (p - 1))
  have he : (r / (3 / 10 : ℝ)) ^ (p - 1) * (3 / 10 : ℝ) ^ (p - 1) = r ^ (p - 1) := by
    rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 10) (p - 1)).ne']
  rw [he] at hscaled
  have hk : 1 ≤ (2 : ℝ) ^ (1 / p) := Real.one_le_rpow (by norm_num) (one_div_pos.mpr hp0).le
  have hC0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 499 / 500).trans hC
  have hkc := mul_le_mul_of_nonneg_right hk hC0
  simp only [one_mul] at hkc
  have hcoef : (22 / 25 : ℝ) ≤ (2 : ℝ) ^ (1 / p) * C := by linarith only [hC, hkc]
  have h := mul_le_mul_of_nonneg_right hcoef
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) (p - 1))
  nlinarith only [hscaled, h]

theorem pair_Q_log_guard {p r b kh U : ℝ} (hp : 2 < p) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hk : (2 : ℝ) ^ (1 / p) ≤ kh) (hU : (3 / 10 : ℝ) ^ p ≤ U) (hU1 : U < 1)
    (hcap : kh * b < 3 / 10)
    (hpaid : kh * b ≤ (11 / 20 : ℝ) * (p - 2) * (1 - U) * (3 / 10 - kh * b)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ≤ 11 * (p - 2) / 20 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hb := largePairB_pos hp0 (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
  have hQp : (3 / 10 : ℝ) ^ p < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hp0
  have hb1 : largePairB p (3 / 10) ≤ 1 :=
    (largePairB_tangent (by linarith only [hp] : 1 ≤ p) (by norm_num) (by norm_num)).trans
      (sub_le_self _ (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) p) hp0.le))
  have hk0 : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hkh0 : 0 ≤ kh := hk0.le.trans hk
  have hb0 : 0 ≤ b := hr.trans hrb
  have hcap0 := mul_nonneg hkh0 hb0
  have hkr := mul_le_mul hk hrb hr hkh0
  have hprod := mul_le_mul hkr hb1 hb.le hcap0
  have hdist : 3 / 10 - kh * b ≤ (3 / 10 : ℝ) * largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) := by
    dsimp only [largePairD, largePairV]
    norm_num
    simp only [one_div] at hprod
    nlinarith only [hprod]
  have hdist0 : 0 < (3 / 10 : ℝ) * largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) :=
    (sub_pos.mpr hcap).trans_le hdist
  have hd : 0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) := by nlinarith only [hdist0]
  have hpredEq : largePairB p (3 / 10) ^ (p - 1) =
      (1 - (3 / 10 : ℝ) ^ p) / largePairB p (3 / 10) := by
    apply (eq_div_iff hb.ne').mpr
    rw [← Real.rpow_add_one hb.ne', sub_add_cancel, largePairB_rpow hp0 (by norm_num) (by norm_num)]
  have hpred : 1 - U ≤ largePairB p (3 / 10) ^ (p - 1) := by
    rw [hpredEq]
    apply (le_div_iff₀ hb).mpr
    have h := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 1 - U by linarith only [hU1])
    nlinarith only [h, hU]
  have hden0 : 0 < (1 - U) * (3 / 10 - kh * b) := mul_pos (sub_pos.mpr hU1) (sub_pos.mpr hcap)
  have hden := mul_le_mul hpred hdist (sub_nonneg.mpr hcap.le)
    (Real.rpow_nonneg hb.le (p - 1))
  have hactual0 : 0 < largePairB p (3 / 10) ^ (p - 1) *
      ((3 / 10 : ℝ) * largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10)) := hden0.trans_le hden
  have hratio := (div_le_div_of_nonneg_right hkr hactual0.le).trans
    (div_le_div_of_nonneg_left hcap0 hden0 hden)
  have hbudget : (kh * b) / ((1 - U) * (3 / 10 - kh * b)) ≤ 11 * (p - 2) / 20 := by
    apply (div_le_iff₀ hden0).mpr
    nlinarith only [hpaid]
  refine ⟨hd, ?_⟩
  have h := hratio.trans hbudget
  convert h using 1 <;> dsimp only [largePairL] <;> ring

end HlawkaSchatten.AboveExponent.Uniform
