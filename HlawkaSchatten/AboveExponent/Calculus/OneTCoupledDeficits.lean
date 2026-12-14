/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.DColumnQuantitative
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Coupling the two original negative-column deficits

The comparison retains the crossed denominators. It uses no independent
row budget, numerical premise or new calibration.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem reciprocal_power_jensen {e u v : ℝ} (he : 1 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    1 / (1 + ((u + v) / 2) ^ (1 / e)) ^ e ≤
      (1 / (1 + u ^ (1 / e)) ^ e + 1 / (1 + v ^ (1 / e)) ^ e) / 2 := by
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hr0 : 0 ≤ 1 / e := (one_div_pos.mpr he0).le
  have hr1 : 1 / e ≤ 1 := (div_le_one he0).mpr he
  let B := 1 + u ^ (1 / e)
  let C := 1 + v ^ (1 / e)
  let M := (u + v) / 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBC : 0 < B + C := add_pos hB hC
  have hM : 0 < 1 + M ^ (1 / e) := by positivity
  have hc := (Real.concaveOn_rpow hr0 hr1).2 hu hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmean : (u ^ (1 / e) + v ^ (1 / e)) / 2 ≤ M ^ (1 / e) := by
    convert hc using 1 <;> congr 1 <;> ring
  have hden : 1 / (1 + M ^ (1 / e)) ≤ 2 / (B + C) := by
    apply (div_le_div_iff₀ hM hBC).mpr
    dsimp only [B, C]
    linarith only [hmean]
  have hharm : 2 / (B + C) ≤ (1 / B + 1 / C) / 2 := by
    apply (div_le_div_iff₀ hBC (by norm_num : (0 : ℝ) < 2)).mpr
    apply (mul_le_mul_iff_right₀ (mul_pos hB hC)).mp
    have hid : (1 / B + 1 / C) * (B + C) * (B * C) - 4 * (B * C) = (B - C) ^ 2 := by
      field_simp [hB.ne', hC.ne']
      <;> ring
    nlinarith only [hid, sq_nonneg (B - C)]
  have hrec : 1 / (1 + M ^ (1 / e)) ≤ (1 / 2) * (1 / B) + (1 / 2) * (1 / C) := by
    linarith only [hden.trans hharm]
  have hpower := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (1 + M ^ (1 / e))) hrec he0.le
  have hconv := (convexOn_rpow he).2 (by positivity : 0 ≤ 1 / B)
    (by positivity : 0 ≤ 1 / C) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hfinal := hpower.trans hconv
  rw [Real.div_rpow (by norm_num) hM.le, Real.div_rpow (by norm_num) hB.le,
    Real.div_rpow (by norm_num) hC.le] at hfinal
  simp only [Real.one_rpow] at hfinal
  change 1 / (1 + M ^ (1 / e)) ^ e ≤ (1 / B ^ e + 1 / C ^ e) / 2
  linarith only [hfinal]

/-- The crossed two-deficit comparison from the original one-positive-column proof. -/
theorem oneT_coupled_reciprocal_deficits {e u v : ℝ} (he : 1 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) / (1 + ((u + v) / 2) ^ (1 / e)) ^ e ≤
      u / (1 + v ^ (1 / e)) ^ e + v / (1 + u ^ (1 / e)) ^ e := by
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hr0 : 0 ≤ 1 / e := (one_div_pos.mpr he0).le
  let B := (1 + u ^ (1 / e)) ^ e
  let C := (1 + v ^ (1 / e)) ^ e
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hcross : 0 ≤ (v - u) * (1 / B - 1 / C) := by
    rcases le_total u v with huv | hvu
    · have hbase := Real.rpow_le_rpow hu huv hr0
      have hpow : B ≤ C := Real.rpow_le_rpow (by positivity) (by linarith only [hbase]) he0.le
      exact mul_nonneg (sub_nonneg.mpr huv)
        (sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hB hpow))
    · have hbase := Real.rpow_le_rpow hv hvu hr0
      have hpow : C ≤ B := Real.rpow_le_rpow (by positivity) (by linarith only [hbase]) he0.le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hvu)
        (sub_nonpos.mpr (div_le_div_of_nonneg_left (by norm_num) hC hpow))
  have hj := mul_le_mul_of_nonneg_left (reciprocal_power_jensen he hu hv) (add_nonneg hu hv)
  change (u + v) / (1 + ((u + v) / 2) ^ (1 / e)) ^ e ≤ u / C + v / B
  change (u + v) * (1 / (1 + ((u + v) / 2) ^ (1 / e)) ^ e) ≤
    (u + v) * ((1 / B + 1 / C) / 2) at hj
  have heq : (u + v) / (1 + ((u + v) / 2) ^ (1 / e)) ^ e =
      (u + v) * (1 / (1 + ((u + v) / 2) ^ (1 / e)) ^ e) := by ring
  rw [heq]
  have halg : (u + v) * ((1 / B + 1 / C) / 2) ≤ u / C + v / B := by
    simp only [div_eq_mul_inv, one_mul] at hcross ⊢
    nlinarith only [hcross]
  exact hj.trans halg

end HlawkaSchatten.AboveExponent
