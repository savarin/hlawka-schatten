/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPowerDecay
/-! # Original Q4 whole negative off-pair reserve by the exact closed convex chord -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_negative_reserve {p ell z : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : 0 < ell) (hpl : (47 / 25 : ℝ) ≤ p * ell)
    (hz0 : 0 ≤ z) (hz1 : z ≤ (69 / 100 : ℝ)) :
    ell * (1 - (57 / 100 : ℝ) * z) ^ (p - 1) + z ^ (p - 1) ≤ ell := by
  let q := z / (69 / 100 : ℝ)
  let v := 1 - (57 / 100 : ℝ) * (69 / 100 : ℝ)
  have hq0 : 0 ≤ q := div_nonneg hz0 (by norm_num)
  have hq1 : q ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 69 / 100)).mpr hz1
  have hs : 1 ≤ p - 1 := by linarith only [hp]
  have hs0 : p - 1 ≠ 0 := by linarith only [hp]
  have hc := convexOn_rpow hs
  have hfirst := hc.2 (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num [v] : (0 : ℝ) ≤ v) (sub_nonneg.mpr hq1) hq0
    (by ring : (1 - q) + q = 1)
  have hsecond := hc.2 (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 69 / 100) (sub_nonneg.mpr hq1) hq0
    (by ring : (1 - q) + q = 1)
  simp only [smul_eq_mul] at hfirst hsecond
  have he1 : (1 - q) * 1 + q * v = 1 - (57 / 100 : ℝ) * z := by
    dsimp only [q, v]
    ring
  have he2 : (1 - q) * 0 + q * (69 / 100 : ℝ) = z := by dsimp only [q]; ring
  rw [he1, Real.one_rpow] at hfirst
  rw [he2, Real.zero_rpow hs0, mul_zero, zero_add] at hsecond
  have hm := mul_le_mul_of_nonneg_left hfirst hell.le
  have he := mul_le_mul_of_nonneg_left (separation_negative_endpoint hp hell hpl) hq0
  change q * (ell * v ^ (p - 1) + (69 / 100 : ℝ) ^ (p - 1)) ≤ q * ell at he
  nlinarith only [hm, he, hsecond]

private theorem grad_nonneg_eq {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    powerGradient p x = x ^ (p - 1) := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    simp only [powerGradient_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [powerGradient_eq_signedPower]
    simp only [signedPower, sign_pos hpos, SignType.coe_one, one_mul, abs_of_pos hpos]

theorem separation_actual_total_minus_pair {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3) (hw : 0 < stationarityTotal X.inputs m)
    (hcap : |X.pairUnit k m| ≤ (69 / 100 : ℝ)) :
    sharpReciprocal p * (stationarityTotal X.inputs m) ^ (p - 1) -
      powerGradient p (X.pairUnit k m) ≤ sharpReciprocal p := by
  have hp1 : 1 < p := by linarith only [hp]
  have hell := (sharp_upper_ray_reciprocal hp).1
  have hw1 := (le_abs_self (stationarityTotal X.inputs m)).trans (separation_total_abs_le_one hp X m)
  by_cases hB : 0 ≤ X.pairUnit k m
  · have hwpow := Real.rpow_le_rpow hw.le hw1 (sub_nonneg.mpr hp1.le)
    rw [Real.one_rpow] at hwpow
    have hm := mul_le_mul_of_nonneg_left hwpow hell.le
    rw [grad_nonneg_eq hp1 hB]
    have hz := Real.rpow_nonneg hB (p - 1)
    linarith only [hm, hz]
  · have hBn : X.pairUnit k m < 0 := lt_of_not_ge hB
    let z := -X.pairUnit k m
    have hz : 0 < z := by dsimp only [z]; linarith only [hBn]
    have hz1 : z ≤ (69 / 100 : ℝ) := by simpa only [z, abs_of_neg hBn] using hcap
    have hraw : lpNorm p (stationarityPair X.inputs k) * X.pairUnit k m =
        stationarityTotal X.inputs m - X.inputs k m := by
      unfold SharpTriple.pairUnit
      rw [mul_div_cancel₀ _ (X.pair_pos k).ne']
      rfl
    have hinput := (le_abs_self (X.inputs k m)).trans
      ((norm_apply_le_lpNorm (le_of_lt hp1) (X.inputs k) m).trans (X.input_le_one k))
    have hPz := mul_le_mul_of_nonneg_right (separation_pair_length_ge057 hp X k) hz.le
    have hW : stationarityTotal X.inputs m ≤ 1 - (57 / 100 : ℝ) * z := by
      dsimp only [z] at hPz ⊢
      nlinarith only [hraw, hinput, hPz]
    have hwpow := Real.rpow_le_rpow hw.le hW (sub_nonneg.mpr hp1.le)
    have hm := mul_le_mul_of_nonneg_left hwpow hell.le
    have hreserve := separation_negative_reserve hp hell (sharp_upper_ray_p_lambda_gt hp).le hz.le hz1
    have hgrad : powerGradient p (X.pairUnit k m) = -z ^ (p - 1) := by
      rw [powerGradient_eq_signedPower]
      simp only [signedPower, sign_neg hBn, SignType.coe_neg, SignType.coe_one,
        neg_mul, one_mul, abs_of_neg hBn, z]
    rw [hgrad]
    linarith only [hm, hreserve]

end HlawkaSchatten.AboveExponent.UpperRay
