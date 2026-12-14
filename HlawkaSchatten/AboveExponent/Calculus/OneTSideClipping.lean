/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTSideFamily

/-!
# Original clipped side weights over their full closed domains

No axis, clipping branch or endpoint is discarded. The original change
of variables is explicit and never divides by1-z.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Capping each nonnegative deficit retains at least the capped total. -/
theorem oneT_min_cap_add {v a b : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min v (a + b) ≤ min v a + min v b := by
  by_cases hav : a ≤ v
  · by_cases hbv : b ≤ v
    · rw [min_eq_right hav, min_eq_right hbv]
      exact min_le_right _ _
    · rw [min_eq_right hav, min_eq_left (le_of_not_ge hbv)]
      exact (min_le_left _ _).trans (by linarith only [ha])
  · rw [min_eq_left (le_of_not_ge hav)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hv hb))

/-- The original rational side weight dominates the clipped affine lower bound. -/
theorem oneT_side_rational_weight_lower {v N d : ℝ} (hN : 0 ≤ N)
    (hvN : v ≤ 4 * N / 5) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    min (v / 2) (3 * N / 10 + 2 * N * d / 5) ≤
      min (v / 2) ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2)) := by
  have hden : 0 < 5 + 2 * d + 5 * d ^ 2 := by nlinarith only [hd.1, sq_nonneg d]
  apply le_min (min_le_left _ _) _
  by_cases hquarter : d ≤ 1 / 4
  · have hp := mul_nonneg hd.1 (sub_nonneg.mpr hquarter)
    have hbound : 5 + 2 * d + 5 * d ^ 2 ≤ 6 := by nlinarith only [hp, hquarter]
    have hminor : 3 * N / 10 + 2 * N * d / 5 ≤
        (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
      apply (le_div_iff₀ hden).mpr
      have hh := mul_nonneg (mul_nonneg hN hd.1)
        (by linarith only [hbound] : 0 ≤ 12 - 2 * (5 + 2 * d + 5 * d ^ 2))
      nlinarith only [hh]
    exact (min_le_right _ _).trans hminor
  · have hpoly : 0 ≤ -5 + 22 * d - 5 * d ^ 2 := by
      have hh := mul_nonneg (by linarith only [hquarter] : 0 ≤ d - 1 / 4)
        (by linarith only [hd.2] : 0 ≤ 83 / 4 - 5 * d)
      nlinarith only [hh]
    have hmajor : 2 * N / 5 ≤ (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
      apply (le_div_iff₀ hden).mpr
      have hh := mul_nonneg hN hpoly
      nlinarith only [hh]
    exact (min_le_left _ _).trans ((by linarith only [hvN] : v / 2 ≤ 2 * N / 5).trans hmajor)

/-- The original final two rows have the constant clipped side weight on the entire domain. -/
theorem oneT_side_rational_weight_constant {v N d : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d)
    (hvN : v ≤ 3 * N / 5) :
    min (v / 2) ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2)) = v / 2 := by
  have hden : 0 < 5 + 2 * d + 5 * d ^ 2 := by nlinarith only [hd, sq_nonneg d]
  have hh : 3 * N / 10 ≤ (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
    apply (le_div_iff₀ hden).mpr
    have hp := mul_nonneg hN hd
    nlinarith only [hp]
  exact min_eq_left ((by linarith only [hvN] : v / 2 ≤ 3 * N / 10).trans hh)

/-- The original z-to-d change is valid at both closed endpoints, without a1-z denominator. -/
theorem oneT_side_weight_z_change {N z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let d := (1 - z) / (1 + z)
    d ∈ Set.Icc (0 : ℝ) 1 ∧
      (N / 2) / (1 + 2 * z ^ 2 / 3) =
        (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
  let d := (1 - z) / (1 + z)
  have hden : 0 < 1 + z := by linarith only [hz.1]
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hz.2) hden.le
  have hd1 : d ≤ 1 := (div_le_one hden).mpr (by linarith only [hz.1])
  have hD : 0 < 5 + 2 * d + 5 * d ^ 2 := by nlinarith only [hd0, sq_nonneg d]
  have hZ : 0 < 1 + 2 * z ^ 2 / 3 := by positivity
  refine ⟨⟨hd0, hd1⟩, ?_⟩
  apply (div_eq_div_iff hZ.ne' hD.ne').mpr
  change (N / 2) * (5 + 2 * d + 5 * d ^ 2) =
    (3 * N / 2) * (1 + d) ^ 2 * (1 + 2 * z ^ 2 / 3)
  simp only [d]
  field_simp [hden.ne']
  <;> ring

end HlawkaSchatten.AboveExponent
