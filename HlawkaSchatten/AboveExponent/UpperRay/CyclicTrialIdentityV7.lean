module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicZBoundsV5

/-! Exact identity for the actual fixed-parameter reciprocal, before estimating its rate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem cyclicB_scaled {p t : ℝ} (hp : 0 < p) (ht : t ≤ 1) :
    cyclicB p t = 2 * (1 + 2 * ((1 - t) / 2) ^ p) ^ (1 / p) := by
  have hr : 0 ≤ 1 - t := by linarith
  have htwo : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
  have he : 2 * |1 - t| ^ p + (2 : ℝ) ^ p =
      (2 : ℝ) ^ p * (1 + 2 * ((1 - t) / 2) ^ p) := by
    rw [abs_of_nonneg hr, Real.div_rpow hr (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [htwo]; ring
  rw [cyclicB, he, Real.mul_rpow (by positivity)
    (show (0 : ℝ) ≤ 1 + 2 * ((1 - t) / 2) ^ p by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show p * (1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

theorem cyclicB_div_A_eq_exp {p t : ℝ} (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cyclicB p t / cyclicA p t = 2 * Real.exp (-cyclicLogGap p t / p) := by
  have hr : 0 ≤ (1 - t) / 2 := by linarith
  have hM : 0 < 1 + 2 * ((1 - t) / 2) ^ p := by positivity
  have hN : 0 < 2 + t ^ p := by positivity
  rw [cyclicB_scaled hp ht1]
  have hA : cyclicA p t = (2 + t ^ p) ^ (1 / p) := by simp only [cyclicA, add_comm]
  rw [hA, Real.rpow_def_of_pos hM, Real.rpow_def_of_pos hN]
  calc
    _ = 2 * (Real.exp (Real.log (1 + 2 * ((1 - t) / 2) ^ p) * (1 / p)) /
        Real.exp (Real.log (2 + t ^ p) * (1 / p))) := by ring
    _ = 2 * Real.exp (Real.log (1 + 2 * ((1 - t) / 2) ^ p) * (1 / p) -
        Real.log (2 + t ^ p) * (1 / p)) := by rw [Real.exp_sub]
    _ = _ := by congr 2; unfold cyclicLogGap; ring

theorem cyclic_trial_reciprocal_identity_of_den_ne {p t : ℝ} (hp : 0 < p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hD : 1 - cyclicZ p t ≠ 0) :
    1 / cyclicRatio p t =
      2 * (1 - Real.exp (-cyclicLogGap p t / p)) / (1 - cyclicZ p t) := by
  have hA := cyclicA_pos (p := p) ht0
  have hN : 3 * cyclicA p t - (3 : ℝ) ^ (1 / p) * (2 - t) ≠ 0 := by
    have he : 3 * cyclicA p t * (1 - cyclicZ p t) =
        3 * cyclicA p t - (3 : ℝ) ^ (1 / p) * (2 - t) := by
      unfold cyclicZ
      field_simp [hA.ne'] <;> ring
    rw [← he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA.ne') hD
  have halg : 1 / cyclicRatio p t =
      2 * (1 - (cyclicB p t / cyclicA p t) / 2) / (1 - cyclicZ p t) := by
    unfold cyclicRatio
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 - t), one_div_div]
    apply (div_eq_div_iff hN hD).mpr
    unfold cyclicZ
    field_simp [hA.ne'] <;> ring
  rw [halg, cyclicB_div_A_eq_exp hp ht0 ht1]
  congr 2
  ring

theorem cyclic_trial_reciprocal_identity {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    1 / cyclicRatio p t =
      2 * (1 - Real.exp (-cyclicLogGap p t / p)) / (1 - cyclicZ p t) := by
  have hZ := cyclicZ_upper hp ht0 ht1
  exact cyclic_trial_reciprocal_identity_of_den_ne (by linarith) (by linarith) ht1
    (by linarith only [hZ])

end HlawkaSchatten.AboveExponent.UpperRay
