module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicDiagonalDecayV3
public import HlawkaSchatten.AboveExponent.UpperRay.DiagonalProfile

/-! Exact total-row scalar transport; the original .24 physical floor is not assumed proved. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

theorem cyclic_a_tight_rate_upper {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 : ℝ) ^ (-(1 / p)) ≤ (309 / 400 : ℝ) *
      Real.exp ((63 / 1000 : ℝ) * (p - 17 / 4)) := by
  have hp0 : 0 < p := by linarith
  have ha := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 3) (c := 309) (d := 400) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at ha
  have ha0 : (3 : ℝ) ^ (-(4 / 17 : ℝ)) ≤ (309 / 400 : ℝ) := by
    simpa only [Real.rpow_neg_eq_inv_rpow, show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] using ha
  have hr : Real.log 3 / ((17 / 4 : ℝ) * p) ≤ (63 / 1000 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (17 / 4 : ℝ) * p)).mpr
    nlinarith only [log_three_upper_for_cyclic_growth, hp]
  have he : (Real.log 3 / (17 / 4 : ℝ)) * (1 - (17 / 4 : ℝ) / p) =
      (Real.log 3 / ((17 / 4 : ℝ) * p)) * (p - 17 / 4) := by
    field_simp [hp0.ne'] <;> ring
  rw [cyclic_a_exponential_identity hp0, he]
  exact mul_le_mul ha0 (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hp))) (Real.exp_pos _).le
      (by norm_num : (0 : ℝ) ≤ 309 / 400)

theorem cyclic_a_power_normalization {p : ℝ} (hp : 0 < p) :
    ((3 : ℝ) ^ (-(1 / p))) ^ p = (1 / 3 : ℝ) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have he : -(1 / p) * p = (-1 : ℝ) := by field_simp [hp.ne']
  rw [he]
  norm_num

theorem cyclic_a_power_minus_two {p : ℝ} (hp : 0 < p) :
    ((3 : ℝ) ^ (-(1 / p))) ^ (p - 2) = 1 / (3 * ((3 : ℝ) ^ (-(1 / p))) ^ 2) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  have ha : 0 < a := by dsimp only [a]; positivity
  have he : a ^ (p - 2) * a ^ 2 = (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    norm_num only [Nat.cast_ofNat]
    rw [show p - 2 + (2 : ℝ) = p by ring]
    exact cyclic_a_power_normalization hp
  apply (eq_div_iff (by positivity : (3 : ℝ) * a ^ 2 ≠ 0)).mpr
  nlinarith only [he]

theorem total_fraction_linear_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 0 < y) (hy1 : y ≤ (1 / 3 : ℝ)) :
    (x / y) * (((13 / 17 : ℝ) - y) / (1 - y) ^ 2) ≤
      ((13 / 17 : ℝ) - x) / (1 - x) ^ 2 := by
  have hx1 : x ≤ (1 / 3 : ℝ) := hxy.trans hy1
  have hxlt : 0 < 1 - x := by linarith
  have hylt : 0 < 1 - y := by linarith
  have hprod : x * y ≤ (1 / 9 : ℝ) := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hy1)]
  have hsq : (1 / 9 : ℝ) ≤ (1 - x - y) ^ 2 := by nlinarith
  have hP : 0 ≤ 1 - 2 * (x + y) + x ^ 2 + x * y + y ^ 2 := by nlinarith only [hprod, hsq]
  have hQ : 0 ≤ x * y * (2 - x - y) := mul_nonneg (mul_nonneg hx hy.le) (by linarith)
  have hfac := mul_nonneg (sub_nonneg.mpr hxy)
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 17) hP) hQ)
  have hden : 0 < y * (1 - y) ^ 2 * (1 - x) ^ 2 := by positivity
  have he : (((13 / 17 : ℝ) - x) / (1 - x) ^ 2 -
      (x / y) * (((13 / 17 : ℝ) - y) / (1 - y) ^ 2)) *
      (y * (1 - y) ^ 2 * (1 - x) ^ 2) =
      (y - x) * ((13 / 17 : ℝ) * (1 - 2 * (x + y) + x ^ 2 + x * y + y ^ 2) +
        x * y * (2 - x - y)) := by
    field_simp [hy.ne', hxlt.ne', hylt.ne'] <;> ring
  nlinarith only [he, hden, hfac]

theorem total_positive_anchor :
    (23 / 40 : ℝ) < (317 / 500 : ℝ) * (13 / 4 : ℝ) / (6 * (309 / 400 : ℝ) ^ 2) := by norm_num

theorem total_negative_anchor :
    (169 / 500 : ℝ) < (317 / 500 : ℝ) * (193 / 250 : ℝ) /
      (3 * (309 / 400 : ℝ) ^ 3) *
        (((13 / 17 : ℝ) - (6 / 25 : ℝ) / (193 / 250 : ℝ)) /
          (1 - (6 / 25 : ℝ) / (193 / 250 : ℝ)) ^ 2) := by norm_num

end HlawkaSchatten.AboveExponent.UpperRay
