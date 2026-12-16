/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.NormalizedDiscriminant

/-! The total-vector discriminant keeps the actual weight between its two ratio bounds. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem uniformLowerAlpha_antitone {p a b : ℝ}
    (hp : 2 ≤ p) (hp3 : p ≤ 3) (hab : a ≤ b) :
    uniformLowerAlpha p b ≤ uniformLowerAlpha p a := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hb0 : 0 ≤ p - 2 := by linarith only [hp]
  have hc0 : 0 ≤ 17 - 3 * p := by linarith only [hp3]
  have h := mul_nonneg (mul_nonneg (mul_nonneg hp0 hb0) hc0) (sub_nonneg.mpr hab)
  unfold uniformLowerAlpha
  nlinarith only [h]

theorem uniformLowerAlpha_nonnegative {p w : ℝ}
    (hp : 2 ≤ p) (hp3 : p ≤ 3) (hw : w ≤ 1 / 3) : 0 ≤ uniformLowerAlpha p w := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hb0 : 0 ≤ p - 2 := by linarith only [hp]
  have hy0 : 0 ≤ 3 - p := by linarith only [hp3]
  have ha : 0 ≤ 1 - 2 * w := by linarith only [hw]
  have hb : 0 ≤ 1 - 3 * w := by linarith only [hw]
  unfold uniformLowerAlpha
  exact mul_nonneg (mul_nonneg hp0 hb0) (add_nonneg (div_nonneg ha (by norm_num))
    (div_nonneg (mul_nonneg hy0 hb) (by norm_num)))

theorem total_normalized_discriminant {p theta k Ylo Yh wlo wh j : ℝ}
    (hp : 2 ≤ p) (hp3 : p ≤ 3) (hk : 0 ≤ k) (hYlo : 0 < Ylo) (hYh : 0 < Yh)
    (hthetaLo : wlo / Yh ≤ theta) (hthetaHi : theta ≤ wh / Ylo) (htheta3 : theta ≤ 1 / 3)
    (hj : j = Yh * uniformLowerAlpha p (wlo / Yh))
    (hpaid : 3 * j ^ 2 * Ylo <
      4 * k * ((p - 1) * (Ylo - wh) / 2 - k * Ylo) * Yh ^ 2) :
    uniformLowerAlpha p theta ^ 2 ≤ 4 * k * (curvatureHalfWeight p theta - k) * (1 / 3) := by
  have halpha0 := uniformLowerAlpha_nonnegative hp hp3 htheta3
  have halpha : uniformLowerAlpha p theta ≤ j / Yh := by
    have h := uniformLowerAlpha_antitone hp hp3 hthetaLo
    have he : uniformLowerAlpha p (wlo / Yh) = j / Yh := by
      apply (eq_div_iff hYh.ne').mpr
      nlinarith only [hj]
    rw [he] at h
    exact h
  have hsquare := pow_le_pow_left₀ halpha0 halpha 2
  let Hbar : ℝ := ((p - 1) * (Ylo - wh) / 2) / Ylo
  have hclear : 3 * j ^ 2 < 4 * k * (Hbar - k) * Yh ^ 2 := by
    apply (mul_lt_mul_iff_left₀ hYlo).mp
    convert hpaid using 1 <;> dsimp only [Hbar] <;> field_simp [hYlo.ne'] <;> ring
  have hfrac : (j / Yh) ^ 2 < 4 * k * (Hbar - k) / 3 := by
    rw [div_pow]
    apply (div_lt_iff₀ (sq_pos_of_pos hYh)).mpr
    nlinarith only [hclear]
  have hH : Hbar ≤ curvatureHalfWeight p theta := by
    dsimp only [Hbar]
    apply (div_le_iff₀ hYlo).mpr
    have ht := (le_div_iff₀ hYlo).mp hthetaHi
    have hs : 0 ≤ p - 1 := by linarith only [hp]
    have h := mul_le_mul_of_nonneg_left ht hs
    unfold curvatureHalfWeight
    nlinarith only [h]
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hH k)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hk)
  have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 3)
  have hfinal := hsquare.trans (hfrac.le.trans hdiv)
  simpa only [div_eq_mul_inv, one_mul] using hfinal

end HlawkaSchatten.AboveExponent.Uniform
