module

public import HlawkaSchatten.AboveExponent.UpperRay.DiagonalProfile
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuAnchorsV2

/-! Original Q7 uniform pair coefficient transport; actual numeric endpoint payments are separate. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem pair_radius_eta_square {R b0 : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ (693 / 1000 : ℝ))
    (hb0 : (116 / 125 : ℝ) ≤ b0) : R ^ 2 ≤ (147 / 200 : ℝ) ^ 2 * b0 := by
  have hsq := pow_le_pow_left₀ hR0 hR1 2
  nlinarith only [hsq, hb0]

theorem pair_second_ratio_half {R b0 : ℝ} (hR1 : R ≤ (693 / 1000 : ℝ))
    (hb0 : (116 / 125 : ℝ) ≤ b0) : (3 / 20 : ℝ) * R / ((147 / 200 : ℝ) * b0) ≤ (1 / 2 : ℝ) := by
  have hb : 0 < b0 := by linarith only [hb0]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (147 / 200 : ℝ) * b0)).mpr
  nlinarith only [hR1, hb0]

theorem pair_first_power_uniform {p R b b0 k : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hR : 0 < R) (hb0 : 0 < b0) (hb : b0 ≤ b) (hk : k ≤ 1)
    (hratio : R ^ 2 ≤ (147 / 200 : ℝ) ^ 2 * b0) :
    R ^ (p - 2) * b ^ k / (b ^ ((p - 1) / 2) * (147 / 200 : ℝ) ^ (p - 17 / 4)) ≤
      R ^ (9 / 4 : ℝ) * b0 ^ k / b0 ^ (13 / 8 : ℝ) := by
  have hbpos : 0 < b := hb0.trans_le hb
  have hEta : 0 < (147 / 200 : ℝ) := by norm_num
  have hlog := Real.log_le_log (sq_pos_of_pos hR) hratio
  rw [Real.log_pow, Real.log_mul (by positivity : (147 / 200 : ℝ) ^ 2 ≠ 0) hb0.ne', Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hbdiff : 0 ≤ Real.log b - Real.log b0 := sub_nonneg.mpr (Real.log_le_log hb0 hb)
  have hm1 := mul_nonpos_of_nonpos_of_nonneg
    (show k - (p - 1) / 2 ≤ 0 by linarith only [hk, hp]) hbdiff
  have hm2 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (p - 17 / 4) / 2 by linarith only [hp])
    (show 2 * Real.log R - 2 * Real.log (147 / 200 : ℝ) - Real.log b0 ≤ 0 by linarith only [hlog])
  have heL : R ^ (p - 2) * b ^ k / (b ^ ((p - 1) / 2) * (147 / 200 : ℝ) ^ (p - 17 / 4)) =
      Real.exp ((p - 2) * Real.log R + (k - (p - 1) / 2) * Real.log b -
        (p - 17 / 4) * Real.log (147 / 200 : ℝ)) := by
    simp only [Real.rpow_def_of_pos hR, Real.rpow_def_of_pos hbpos, Real.rpow_def_of_pos hEta]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have heR : R ^ (9 / 4 : ℝ) * b0 ^ k / b0 ^ (13 / 8 : ℝ) =
      Real.exp ((9 / 4 : ℝ) * Real.log R + (k - 13 / 8) * Real.log b0) := by
    simp only [Real.rpow_def_of_pos hR, Real.rpow_def_of_pos hb0]
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [heL, heR]
  exact Real.exp_le_exp.mpr (by nlinarith only [hm1, hm2])

theorem pair_polynomial_growth_decay {p c : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hc : 0 < c) (hc1 : c ≤ (1 / 2 : ℝ)) :
    (p / (17 / 4 : ℝ)) * ((p - 1) / (13 / 4 : ℝ)) * c ^ (p - 17 / 4) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < p - 1 := by linarith
  have h1 : p / (17 / 4 : ℝ) ≤ Real.exp ((p - 17 / 4) / (17 / 4 : ℝ)) := by
    have h := Real.add_one_le_exp ((p - 17 / 4) / (17 / 4 : ℝ))
    nlinarith only [h]
  have h2 : (p - 1) / (13 / 4 : ℝ) ≤ Real.exp ((p - 17 / 4) / (13 / 4 : ℝ)) := by
    have h := Real.add_one_le_exp ((p - 17 / 4) / (13 / 4 : ℝ))
    nlinarith only [h]
  have h12 := mul_le_mul h1 h2 (by positivity : 0 ≤ (p - 1) / (13 / 4 : ℝ)) (Real.exp_pos _).le
  have hm := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hc.le (p - 17 / 4))
  have hlog : Real.log c ≤ -(69 / 100 : ℝ) := by
    have h := Real.log_le_log hc hc1
    have he : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    rw [he] at h
    linarith only [h, log_two_gt_069]
  have he : Real.exp ((p - 17 / 4) / (17 / 4 : ℝ)) * Real.exp ((p - 17 / 4) / (13 / 4 : ℝ)) *
      c ^ (p - 17 / 4) =
      Real.exp (((4 / 17 : ℝ) + (4 / 13 : ℝ) + Real.log c) * (p - 17 / 4)) := by
    rw [Real.rpow_def_of_pos hc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  have hfinal : Real.exp (((4 / 17 : ℝ) + (4 / 13 : ℝ) + Real.log c) * (p - 17 / 4)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlog]) (sub_nonneg.mpr hp)
  exact hm.trans hfinal

end HlawkaSchatten.AboveExponent.UpperRay
