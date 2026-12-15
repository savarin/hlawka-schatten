/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialFirstExtra
public import HlawkaSchatten.DiagonalConstruction.Cyclic

/-! # The literal two factors in the fixed upper-ray trial

The logarithmic excess is identified with the original norm quotient.
Every denominator retains its positive domain on the closed upper ray.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
open HlawkaSchatten.DiagonalConstruction

noncomputable def base (p : ℝ) : ℝ := 2 * (1 - (2 : ℝ) ^ (-(1 / p)))
noncomputable def firstFactor (p : ℝ) : ℝ :=
  (1 - 1 / cyclicA p (73 / 100 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / p)))
noncomputable def secondFactor (p : ℝ) : ℝ :=
  3 / (3 - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) / cyclicA p (73 / 100 : ℝ))
noncomputable def envelope (p : ℝ) : ℝ := firstFactor p * secondFactor p

theorem size_ge_one {p : ℝ} (hp : 0 < p) : 1 ≤ cyclicA p (73 / 100 : ℝ) := by
  unfold cyclicA
  have h := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 73 / 100) p
  exact Real.one_le_rpow (by linarith only [h]) (one_div_pos.mpr hp).le

theorem size_pos (p : ℝ) : 0 < cyclicA p (73 / 100 : ℝ) := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

theorem two_reciprocal_power (p : ℝ) : (2 : ℝ) ^ (-(1 / p)) = 1 / Real.exp (u p) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : Real.log (2 : ℝ) * (-(1 / p)) = -u p := by unfold u; ring
  rw [he, Real.exp_neg, one_div]

theorem base_pos {p : ℝ} (hp : 0 < p) : 0 < base p := by
  have hu : 0 < u p := div_pos (Real.log_pos (by norm_num)) hp
  have he : 1 < Real.exp (u p) := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hu
  have hi : 1 / Real.exp (u p) < 1 := (div_lt_one (Real.exp_pos _)).mpr he
  rw [base, two_reciprocal_power]
  exact mul_pos (by norm_num) (sub_pos.mpr hi)

theorem root_ratio_le_three_halves {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 : ℝ) ^ (1 / p) / cyclicA p (73 / 100 : ℝ) ≤ 3 / 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hpower : (3 : ℝ) ^ (4 / 17 : ℝ) ≤ 3 / 2 := by
    have hh := (Checks.RationalPower.natRat_rpow_le_iff
      (a:=3) (b:=1) (c:=3) (d:=2) (m:=4) (n:=17)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! hh using 1 <;> norm_num
  have hexp : 1 / p ≤ (4 / 17 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith only [hp])
  have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
  have hs := size_ge_one hp0
  have hroot : 0 ≤ (3 : ℝ) ^ (1 / p) := Real.rpow_nonneg (by norm_num) _
  have hdiv : (3 : ℝ) ^ (1 / p) / cyclicA p (73 / 100 : ℝ) ≤ (3 : ℝ) ^ (1 / p) := by
    apply (div_le_iff₀ (size_pos p)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hroot
  exact hdiv.trans (hr.trans hpower)

theorem second_denominator_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < 3 - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) / cyclicA p (73 / 100 : ℝ) := by
  have h := root_ratio_le_three_halves hp
  rw [mul_div_assoc]
  linarith only [h]

private theorem first_factor_algebra {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a - 1 ≠ 0) :
    (1 - 1 / (a * b)) / (1 - 1 / a) = 1 + (1 - 1 / b) / (a - 1) := by
  have hq : 1 - 1 / a ≠ 0 := by
    have he : 1 - 1 / a = (a - 1) / a := by field_simp [ha] <;> ring
    rw [he]
    exact div_ne_zero ha1 ha
  field_simp [ha, hb, ha1, hq] <;> ring

theorem firstFactor_eq_one_add_extra {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    firstFactor p = 1 + extra p := by
  have hv := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 73 / 100) p
  have hlog : Real.log ((73 / 100 : ℝ) ^ p + 2) = Real.log 2 + increment p := by
    have he : (73 / 100 : ℝ) ^ p + 2 = 2 * (1 + (73 / 100 : ℝ) ^ p / 2) := by ring
    unfold increment
    rw [he, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (show 1 + (73 / 100 : ℝ) ^ p / 2 ≠ 0 by positivity)]
  have hsize : cyclicA p (73 / 100 : ℝ) = Real.exp (u p + z p) := by
    unfold cyclicA
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < (73 / 100 : ℝ) ^ p + 2 by positivity), hlog]
    congr 1
    unfold u z
    ring
  have hu := (parameters_small hp).1
  have ha1 : Real.exp (u p) - 1 ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hu
  unfold firstFactor
  rw [hsize, Real.exp_add, two_reciprocal_power]
  unfold extra
  rw [Real.exp_neg]
  convert! first_factor_algebra (a:=Real.exp (u p)) (b:=Real.exp (z p))
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) ha1 using 1 <;> simp only [one_div]

end HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
