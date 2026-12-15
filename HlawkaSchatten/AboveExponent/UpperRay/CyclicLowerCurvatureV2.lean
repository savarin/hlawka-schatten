module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicUpperBranchV2

/-! Strict lower-half curvature of the actual cyclic cost on the whole closed upper ray. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem cyclicA_curvature_denominator_upper {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cyclicA p t ^ (2 * p - 1) ≤ 9 := by
  have hp0 : 0 < p := by linarith
  have htp := Real.rpow_le_one ht0 ht1 hp0.le
  have htn := Real.rpow_nonneg ht0 p
  have hA : 1 ≤ cyclicA p t := by
    unfold cyclicA
    exact Real.one_le_rpow (by linarith only [htn]) (one_div_nonneg.mpr hp0.le)
  have hle := Real.rpow_le_rpow_of_exponent_le hA (show 2 * p - 1 ≤ 2 * p by linarith)
  have he : cyclicA p t ^ (2 * p) = (cyclicA p t ^ p) ^ 2 := by
    rw [show 2 * p = p * 2 by ring, Real.rpow_mul (cyclicA_pos ht0).le, Real.rpow_two]
  rw [he, cyclicA_rpow hp0 ht0] at hle
  have hs : (t ^ p + 2) ^ 2 ≤ 9 := by nlinarith only [htp, htn]
  exact hle.trans hs

theorem cyclicB_curvature_ratio_upper {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (t : ℝ) :
    (2 : ℝ) ^ p / cyclicB p t ^ (2 * p - 1) ≤ (53 / 500 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hB := cyclicB_ge_two hp0 t
  have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hB
    (by linarith : 0 ≤ 2 * p - 1)
  have hh := div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * p - 1)) hpow
  have he : (2 : ℝ) ^ p / (2 : ℝ) ^ (2 * p - 1) = (1 / 2 : ℝ) ^ (p - 1) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      show p - (2 * p - 1) = -(p - 1) by ring, Real.rpow_neg_eq_inv_rpow]
    norm_num
  rw [he] at hh
  exact hh.trans ((Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by linarith : (13 / 4 : ℝ) ≤ p - 1)).trans half_power_fixed_upper)

theorem cyclicCostCurvature_pos_lower {p ell t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : ell ≤ (639 / 1000 : ℝ)) (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < cyclicCostCurvature p ell t := by
  have htpos : 0 < t := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hcoef : 0 ≤ 2 - ell := by linarith
  have hA := cyclicA_pos (p := p) htpos.le
  have hden := cyclicA_curvature_denominator_upper hp htpos.le ht1
  have hfirst := div_le_div_of_nonneg_left
    (mul_nonneg hcoef (Real.rpow_nonneg htpos.le (p - 2)))
    (Real.rpow_pos_of_pos hA (2 * p - 1)) hden
  have hpairpow := Real.rpow_le_rpow (sub_nonneg.mpr ht1)
    (show 1 - t ≤ t by linarith) (by linarith : 0 ≤ p - 2)
  have hpair := mul_le_mul (cyclicB_curvature_ratio_upper hp t) hpairpow
    (Real.rpow_nonneg (sub_nonneg.mpr ht1) (p - 2)) (by norm_num : (0 : ℝ) ≤ 53 / 500)
  have hbracket : 2 * t ^ (p - 2) * ((2 - ell) / 9 - (53 / 500 : ℝ)) ≤
      2 * (2 - ell) * t ^ (p - 2) / cyclicA p t ^ (2 * p - 1) -
        2 * (2 : ℝ) ^ p * |1 - t| ^ (p - 2) / cyclicB p t ^ (2 * p - 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
    simp only [div_eq_mul_inv] at hfirst hpair ⊢
    nlinarith only [hfirst, hpair]
  have hm := mul_le_mul_of_nonneg_left hbracket hp1.le
  have hpositive : 0 < (p - 1) * (2 * t ^ (p - 2) *
      ((2 - ell) / 9 - (53 / 500 : ℝ))) := by
    exact mul_pos hp1 (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos htpos _))
      (by linarith only [hell]))
  exact hpositive.trans_le hm

end HlawkaSchatten.AboveExponent.UpperRay
