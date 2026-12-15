module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortDiagonalTableV3
public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! Original .669 input power ceiling from the same affine lower envelope for A. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_input_ceiling_fixed :
    (1000 / 669 : ℝ) ^ (13 / 17 : ℝ) < (1361 / 1000 : ℝ) := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1000 / 669) _)
    (by norm_num : (0 : ℝ) ≤ 1361 / 1000) (by norm_num : (0 : ℝ) < 17)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000 / 669)]
  norm_num [Real.rpow_natCast]

theorem short_input_coefficient_envelope {p A : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hA : (1361 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - (17 / 4 : ℝ) / p) ≤ A) :
    (1000 / 669 : ℝ) ^ ((p - 1) / p) < A := by
  have hp0 : 0 < p := by linarith only [hp]
  let h : ℝ := (17 / 4 : ℝ) / p
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := by dsimp only [h]; exact (div_le_one hp0).mpr hp
  have hc := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 1000 / 669)).2
    (show (13 / 17 : ℝ) ∈ univ from trivial) (show (1 : ℝ) ∈ univ from trivial)
    hh.le (sub_nonneg.mpr hh1) (show h + (1 - h) = (1 : ℝ) by ring)
  simp only [smul_eq_mul, Real.rpow_one] at hc
  have he : h * (13 / 17 : ℝ) + (1 - h) * 1 = (p - 1) / p := by
    dsimp only [h]
    field_simp [hp0.ne'] <;> ring
  rw [he] at hc
  have hfirst := mul_lt_mul_of_pos_left short_input_ceiling_fixed hh
  have hsecond := mul_le_mul_of_nonneg_left
    (show (1000 / 669 : ℝ) ≤ 1941 / 1000 by norm_num) (sub_nonneg.mpr hh1)
  change (1361 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - h) ≤ A at hA
  nlinarith only [hc, hfirst, hsecond, hA]

theorem short_input_power_ceiling {p A u : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hA : (1361 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - (17 / 4 : ℝ) / p) ≤ A)
    (hu : 0 ≤ u) (hrow : A * u ^ (p - 1) ≤ 1) : u ^ p < (669 / 1000 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hAe := short_input_coefficient_envelope hp hA
  have hAp : 0 < A := (Real.rpow_pos_of_pos (by norm_num) _).trans hAe
  have hq : 0 < p / (p - 1) := div_pos hp0 hs0
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1000 / 669) _) hAe hq
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000 / 669)] at hpow
  have hexp : ((p - 1) / p) * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hs0.ne']
  rw [hexp, Real.rpow_one] at hpow
  have hule : u ^ (p - 1) ≤ 1 / A := (le_div_iff₀ hAp).mpr (by nlinarith only [hrow])
  have hur := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hule hq.le
  rw [← Real.rpow_mul hu, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hAp.le,
    Real.one_rpow] at hur
  have hexp2 : (p - 1) * (p / (p - 1)) = p := by field_simp [hs0.ne']
  rw [hexp2] at hur
  have hsmall : 1 / A ^ (p / (p - 1)) < (669 / 1000 : ℝ) := by
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos hAp _)).mpr
    nlinarith only [hpow]
  exact hur.trans_lt hsmall

end HlawkaSchatten.AboveExponent.UpperRay
