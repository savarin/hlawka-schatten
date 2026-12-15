module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicRatioBounds
public import HlawkaSchatten.AboveExponent.Cyclic.CostCalculus
public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Strict increase on the upper half of the original closed cyclic interval. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

theorem half_power_fixed_upper :
    (1 / 2 : ℝ) ^ (13 / 4 : ℝ) ≤ (53 / 500 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 2) (c := 53) (d := 500) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem cyclic_head_gradient_lower {p t : ℝ} (hp : 1 < p) (ht : 1 ≤ t) :
    (3 : ℝ) ^ (1 / p) / 3 ≤ t ^ (p - 1) / cyclicA p t ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hA := cyclicA_pos (p := p) ht0
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    (cyclic_t_over_A_lower hp0 ht) (by linarith : 0 ≤ p - 1)
  rw [Real.div_rpow ht0 hA.le] at hpow
  have he : ((3 : ℝ) ^ (-(1 / p))) ^ (p - 1) = (3 : ℝ) ^ (1 / p) / 3 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show -(1 / p) * (p - 1) = 1 / p - 1 by field_simp [hp0.ne']; ring]
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  rwa [he] at hpow

theorem powerGradient_nonnegative_eq {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    powerGradient p x = x ^ (p - 1) := by
  rcases hx.eq_or_lt with hzero | hxpos
  · subst x
    rw [powerGradient_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · unfold powerGradient
    rw [abs_of_pos hxpos, ← Real.rpow_add_one hxpos.ne']
    congr 1
    ring

theorem cyclic_pair_gradient_upper {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : 1 ≤ t) (ht1 : t ≤ 2) :
    (t - 1) ^ (p - 1) / cyclicB p t ^ (p - 1) ≤ (53 / 500 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hB := cyclicB_ge_two hp0 t
  have hratio := cyclic_pair_ratio_le_half hp0 ht0 ht1
  have hpow := Real.rpow_le_rpow hratio.1 hratio.2 (by linarith : 0 ≤ p - 1)
  rw [Real.div_rpow (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ cyclicB p t)] at hpow
  exact hpow.trans ((Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by linarith : (13 / 4 : ℝ) ≤ p - 1)).trans half_power_fixed_upper)

theorem cyclicCostSlope_pos_upper {p ell t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : ell ≤ (639 / 1000 : ℝ)) (ht0 : 1 ≤ t) (ht1 : t ≤ 2) :
    0 < cyclicCostSlope p ell t := by
  have hp1 : 1 < p := by linarith
  have hhead := cyclic_head_gradient_lower hp1 ht0
  have hpair := cyclic_pair_gradient_upper hp ht0 ht1
  have hcoef : 0 ≤ 2 - ell := by linarith
  have hm := mul_le_mul_of_nonneg_left hhead hcoef
  have hroot : 1 ≤ (3 : ℝ) ^ (1 / p) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hweight : (722 / 1000 : ℝ) * (3 : ℝ) ^ (1 / p) ≤
      (2 - 2 * ell) * (3 : ℝ) ^ (1 / p) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hg : powerGradient p (1 - t) = -(t - 1) ^ (p - 1) := by
    rw [show 1 - t = -(t - 1) by ring, powerGradient_neg,
      powerGradient_nonnegative_eq hp1 (by linarith)]
  unfold cyclicCostSlope
  rw [hg]
  have hm' : (2 - ell) * ((3 : ℝ) ^ (1 / p) / 3) ≤
      (2 - ell) * t ^ (p - 1) / cyclicA p t ^ (p - 1) := by
    simpa only [mul_div_assoc] using hm
  simp only [mul_neg, neg_div, mul_div_assoc]
  nlinarith only [hm, hpair, hroot, hweight]

end HlawkaSchatten.AboveExponent.UpperRay
