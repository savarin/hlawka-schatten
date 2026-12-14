/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyVariance

/-!
# The original weighted second moment of the entropy score

The centered mean vanishes on the full closed simplex. The full variance
bound and the actual entropy range are supplied internally by preceding roots.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

/-- The weighted second-moment bound retains all zero probability atoms. -/
theorem entropyGradientScore_L2_sq {p : ℝ} (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    ∑ i, r i * (entropyGradientScore p r i) ^ 2 ≤ (23 / 25 : ℝ) ^ 2 := by
  have hpLo : (27 / 10 : ℝ) ≤ p := hp.1
  have hp0 : 0 < p := by linarith only [hpLo]
  let H := threeEntropy r
  let m := (H - 11 / 20) / p
  obtain ⟨hH0, hH1⟩ := threeEntropy_bounds r hr hs
  have hHabs : |H - 11 / 20| ≤ (11 / 20 : ℝ) := by
    apply abs_le.mpr
    constructor
    · dsimp only [H]
      linarith only [hH0]
    · dsimp only [H]
      linarith only [hH1, Real.log_three_lt_d9]
  have hm : |m| ≤ (11 / 54 : ℝ) := by
    dsimp only [m]
    rw [abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).mpr
    calc
      _ ≤ (11 / 20 : ℝ) := hHabs
      _ ≤ (11 / 54 : ℝ) * p := by nlinarith only [hpLo]
  have hm2 : m ^ 2 ≤ (11 / 54 : ℝ) ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hm)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 54) (abs_nonneg m))
    nlinarith only [hmul, sq_abs m]
  have hlog : (∑ i, r i * Real.log (r i)) = -H := by
    simp only [H, threeEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  have hmean : (∑ i, r i * (Real.log (r i) + H)) = 0 := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hlog, hs]
    ring
  have hi (i : Fin 3) : r i * (entropyGradientScore p r i) ^ 2 =
      r i * (Real.log (r i) + H) ^ 2 - 2 * m * (r i * (Real.log (r i) + H)) +
        m ^ 2 * r i := by
    dsimp only [entropyGradientScore, m, H]
    ring
  have hsum : (∑ i, r i * (entropyGradientScore p r i) ^ 2) =
      (∑ i, r i * (Real.log (r i) + H) ^ 2) + m ^ 2 := by
    simp_rw [hi]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmean, hs]
    ring
  rw [hsum]
  calc
    _ ≤ (4 / 5 : ℝ) + (11 / 54 : ℝ) ^ 2 :=
      add_le_add (threeEntropy_logVariance_le r hr hs) hm2
    _ ≤ (23 / 25 : ℝ) ^ 2 := by norm_num

end HlawkaSchatten.AboveExponent
