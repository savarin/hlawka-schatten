/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.SharpReciprocal
public import HlawkaSchatten.AboveExponent.Cyclic.CostValues
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cyclic trials and the initial reciprocal slope

All bounds concern the actual infimum. The trial adapter proves its
positive denominator, and the initial slope retains the closed threshold.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- A nonpositive cyclic trial cost bounds the actual reciprocal infimum. -/
theorem sharpReciprocal_le_of_cyclicCost_nonpos {p ell t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) (htrial : cyclicCostPerInput p ell t ≤ 0) :
    sharpReciprocal p ≤ ell := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hthree : (3 : ℝ) < (2 : ℝ) ^ p :=
    lt_trans (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℝ))
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  have hroot : (3 : ℝ) ^ (1 / p) < 2 := by
    have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 3) hthree
      (one_div_pos.mpr hp0)
    simpa only [one_div, Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'] using h
  have hA : 1 < cyclicA p t := by
    have hbase : (1 : ℝ) < t ^ p + 2 := by linarith [Real.rpow_nonneg ht0 p]
    simpa only [cyclicA, Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase (one_div_pos.mpr hp0)
  have hprod : (3 : ℝ) ^ (1 / p) * (2 - t) < 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 / p) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1])
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).le
      _ < 3 := by nlinarith only [hroot]
  have hD : 0 < tripleGap (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) := by
    rw [cyclic_tripleGap hp0 ht0, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [hA, hprod]
  have hcost := htrial
  rw [cyclicCostPerInput_eq_gaps hp ell ht] at hcost
  have hquot : gapQuotient p (cyclicX t) (cyclicY t) (cyclicZ t) ≤ ell := by
    apply (div_le_iff₀ hD).mpr
    linarith only [hcost]
  exact (sharpReciprocal_le_gapQuotient hp1 _ _ _ hD).trans hquot

/-- The single trial at one is available for every exponent above one. -/
theorem sharpReciprocal_le_trial_one {p : ℝ} (hp : 1 < p) :
    sharpReciprocal p ≤ 3 * (1 - (3 : ℝ) ^ (-(1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hA : cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by norm_num [cyclicA]
  have hB : cyclicB p 1 = 2 := by
    simp only [cyclicB, sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_add]
    simpa only [one_div] using Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'
  have hD : 0 < tripleGap (lpNorm p) (cyclicX 1) (cyclicY 1) (cyclicZ 1) := by
    rw [cyclic_tripleGap hp0 (by norm_num), hA]
    norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, abs_one, mul_one]
    linarith only [hroot]
  apply (sharpReciprocal_le_gapQuotient hp _ _ _ hD).trans_eq
  rw [gapQuotient, cyclic_pairGapSum (by norm_num), cyclic_tripleGap hp0 (by norm_num),
    hA, hB, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, abs_one, mul_one]
  field_simp
  <;> ring

/-- The logarithmic threshold identity gives an exponential initial reserve. -/
theorem sharpReciprocal_initial_exponential {p : ℝ} (hp : criticalExponent ≤ p) :
    2 * (Real.exp ((1 / criticalExponent - 1 / p) * Real.log 3) - 1) ≤
      1 - sharpReciprocal p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hthreshold : (1 / criticalExponent) * Real.log 3 = Real.log (3 / 2 : ℝ) := by
    unfold criticalExponent
    field_simp [hlog3]
  have hexp : Real.exp ((1 / criticalExponent - 1 / p) * Real.log 3) =
      (3 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / p)) := by
    rw [sub_mul, hthreshold, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [mul_neg, Real.exp_neg]
    ring
  rw [hexp]
  linarith only [sharpReciprocal_le_trial_one hp1]

/-- The tangent bound for the exponential includes the critical endpoint. -/
theorem sharpReciprocal_initial_slope {p : ℝ} (hp : criticalExponent ≤ p) :
    2 * (1 / criticalExponent - 1 / p) * Real.log 3 ≤ 1 - sharpReciprocal p := by
  have hexp := Real.add_one_le_exp ((1 / criticalExponent - 1 / p) * Real.log 3)
  have h := sharpReciprocal_initial_exponential hp
  nlinarith only [hexp, h]

/-- The rational strict slope is used only strictly above the critical exponent. -/
theorem sharpReciprocal_initial_slope_strict {p : ℝ} (hp : criticalExponent < p) :
    (549 / 250 : ℝ) * (1 / criticalExponent - 1 / p) < 1 - sharpReciprocal p := by
  have hcrit : 0 < criticalExponent := by linarith [two_lt_criticalExponent]
  have hdiff : 0 < 1 / criticalExponent - 1 / p :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hcrit hp)
  have hlog : (549 / 500 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h := sharpReciprocal_initial_slope hp.le
  have hm := mul_lt_mul_of_pos_right hlog hdiff
  nlinarith only [h, hm]

/-- The rational lower curve knot is strictly below the actual threshold. -/
theorem criticalExponent_gt_65_24 : (65 / 24 : ℝ) < criticalExponent := by
  have hden : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hpow : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^ (41 : ℕ)) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [criticalExponent]
  apply (lt_div_iff₀ hden).mpr
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog]

end HlawkaSchatten.AboveExponent
