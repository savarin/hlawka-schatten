module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicTrialRateV12
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicMaximumLowerHalfV2
public import HlawkaSchatten.AboveExponent.UpperRay.ExponentialComparisonV4

/-! The original uniform reciprocal lower bound, integrated at a fixed parameter. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set

theorem fixed_parameter_scaled_lower {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    (17 / 4 : ℝ) * (317 / 500 : ℝ) * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) ≤
      scaledCyclicTrial p t := by
  let f : ℝ → ℝ := fun q => scaledCyclicTrial q t
  have hhas (q : ℝ) (hq : q ∈ Ici (17 / 4 : ℝ)) :
      HasDerivAt f (deriv f q) q := by
    obtain ⟨df, hd, _hr⟩ := scaledCyclicTrial_hasDerivAt_rate hq ht0 ht1
    exact hd.differentiableAt.hasDerivAt
  have hrate (q : ℝ) (hq : q ∈ Ici (17 / 4 : ℝ)) :
      0 ≤ deriv f q + (67 / 1000 : ℝ) * f q := by
    obtain ⟨df, hd, hr⟩ := scaledCyclicTrial_hasDerivAt_rate hq ht0 ht1
    change HasDerivAt f df q at hd
    rw [hd.deriv]
    linarith only [hr]
  have hi := exponential_lower_of_derivative f (deriv f) hp hhas hrate
  have hrecip : (317 / 500 : ℝ) ≤ 1 / cyclicRatio (17 / 4 : ℝ) t :=
    fixed_cyclic_reciprocal_lower.le.trans
      (one_div_le_one_div_of_le (cyclicTrial_ratio_pos (le_refl (17 / 4 : ℝ)) ht0 ht1)
        (cyclicRatio_le_constant (by norm_num : (1 : ℝ) < 17 / 4) ⟨ht0, by linarith⟩))
  have hf0 : (17 / 4 : ℝ) * (317 / 500 : ℝ) ≤ f (17 / 4 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hrecip (by norm_num : (0 : ℝ) ≤ 17 / 4)
    dsimp only [f]
    rw [scaledCyclicTrial_eq_actual (le_refl (17 / 4 : ℝ)) ht0 ht1]
    simpa only [mul_one_div] using hh
  have hm := mul_le_mul_of_nonneg_right hf0
    (Real.exp_pos (-(67 / 1000 : ℝ) * (p - 17 / 4))).le
  exact hm.trans hi

theorem cyclic_reciprocal_lower_rate {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (317 / 500 : ℝ) * ((17 / 4 : ℝ) / p) *
        Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) ≤ 1 / cyclicConstant p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨t, ht, hmax⟩ := cyclic_maximum_attained (by linarith : 1 < p)
  have ht1 := (cyclic_maximizer_lt_one hp ht hmax).le
  have hh := fixed_parameter_scaled_lower hp ht.1 ht1
  rw [scaledCyclicTrial_eq_actual hp ht.1 ht1, hmax] at hh
  have he : ((317 / 500 : ℝ) * ((17 / 4 : ℝ) / p) *
      Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4))) * p =
      (17 / 4 : ℝ) * (317 / 500 : ℝ) * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) := by
    field_simp [hp0.ne'] <;> ring
  apply (mul_le_mul_iff_left₀ hp0).mp
  rw [he]
  simpa only [one_div_mul_eq_div] using hh

end HlawkaSchatten.AboveExponent.UpperRay
