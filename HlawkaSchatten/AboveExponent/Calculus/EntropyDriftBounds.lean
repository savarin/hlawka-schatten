/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyDriftFoundations
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal-exponent bounds for the actual entropy drift

The exponent path stays in its closed interval. Its upper affine chord,
not a constant upper exponent, preserves the original integrated constant.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Library logarithm bounds pay the original two strict threshold constants. -/
theorem criticalExponent_mem_drift_interval :
    criticalExponent ∈ Set.Ioo (5419 / 2000 : ℝ) (271 / 100) := by
  have hlog : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hd : 0 < Real.log 3 - Real.log 2 := by
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  unfold criticalExponent
  rw [hlog]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  · apply (div_lt_iff₀ hd).mpr
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- Every reciprocal-exponent point has a positive denominator and both closed bounds. -/
theorem reciprocalExponent_mem {a p z : ℝ} (ha : 0 < a) (hap : a ≤ p)
    (hz : z ∈ Set.Icc 0 (1 / a - 1 / p)) :
    0 < 1 / a - z ∧ 1 / (1 / a - z) ∈ Set.Icc a p := by
  have hp : 0 < p := ha.trans_le hap
  have hd : 0 < 1 / a - z := by
    have := one_div_pos.mpr hp
    linarith only [hz.2, this]
  refine ⟨hd, ?_, ?_⟩
  · apply (le_div_iff₀ hd).mpr
    have he : a * (1 / a) = 1 := by field_simp
    nlinarith only [he, mul_nonneg ha.le hz.1]
  · apply (div_le_iff₀ hd).mpr
    have he : p * (1 / p) = 1 := by field_simp
    nlinarith only [he, mul_le_mul_of_nonneg_left hz.2 hp.le]

/-- The exact secant in reciprocal exponent retains the average of the two endpoint exponents. -/
theorem reciprocalExponent_le_chord {a p z : ℝ} (ha : 0 < a) (hap : a ≤ p)
    (hz : z ∈ Set.Icc 0 (1 / a - 1 / p)) :
    1 / (1 / a - z) ≤ a + a * p * z := by
  have hp : 0 < p := ha.trans_le hap
  have hd := (reciprocalExponent_mem ha hap hz).1
  apply (div_le_iff₀ hd).mpr
  have hid : (a + a * p * z) * (1 / a - z) - 1 =
      a * p * z * (1 / a - 1 / p - z) := by
    field_simp [ha.ne', hp.ne']
    <;> ring
  have hnn : 0 ≤ a * p * z * (1 / a - 1 / p - z) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le hp.le) hz.1) (sub_nonneg.mpr hz.2)
  linarith only [hid, hnn]

/-- The reciprocal path derivative is valid at every point with positive denominator. -/
theorem reciprocalExponent_hasDerivAt {a z : ℝ} (hd : 0 < 1 / a - z) :
    HasDerivAt (fun t : ℝ => 1 / (1 / a - t)) (1 / (1 / a - z) ^ 2) z := by
  have h := ((hasDerivAt_const z (1 / a)).sub (hasDerivAt_id z)).inv hd.ne'
  convert! h using 1 <;> simp only [one_div, zero_sub, neg_neg] <;> rfl

/-- The elementary exponential bound requires no series approximation or numerical premise. -/
theorem exp_le_geometric {t : ℝ} (ht : t < 1) :
    Real.exp t ≤ 1 / (1 - t) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp only [neg_add_cancel, Real.exp_zero]
  rw [he] at h
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  nlinarith only [h]

end HlawkaSchatten.AboveExponent
