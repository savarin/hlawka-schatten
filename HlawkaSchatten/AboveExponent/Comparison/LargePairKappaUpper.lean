/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBasicBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The original rational kappa upper bound in the endpoint guard

A fourth-order exponential remainder gives the prescribed quadratic
majorant. The rational guard and all its constants remain unchanged.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem exp_small_quadratic {u : ℝ} (hu : 0 ≤ u) (huU : u ≤ 10 / 27) :
    Real.exp ((347 / 500 : ℝ) * u) ≤ 1 + (347 / 500 : ℝ) * u + (53 / 200 : ℝ) * u ^ 2 := by
  let y := (347 / 500 : ℝ) * u
  have hy : 0 ≤ y := mul_nonneg (by norm_num) hu
  have hyU : y ≤ (13 / 50 : ℝ) := by dsimp only [y]; linarith only [huU]
  have he := Real.exp_bound' hy (by linarith only [hyU] : y ≤ 1) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hc : y ^ 3 ≤ (13 / 50 : ℝ) * y ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hyU)]
  have hsq : y ^ 2 ≤ (13 / 50 : ℝ) ^ 2 := by nlinarith only [hy, hyU]
  have hq : y ^ 4 ≤ (13 / 50 : ℝ) ^ 2 * y ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hsq)]
  dsimp only [y] at he hc hq
  nlinarith only [he, hc, hq, sq_nonneg u]

/-- The exact rational majorant prescribed by the original endpoint guard bounds kappa uniformly. -/
theorem largePair_kappa_rational_upper {e p : ℝ} (he : (27 / 10 : ℝ) ≤ e) (hep : e ≤ p) :
    (2 : ℝ) ^ (1 / p) ≤ 1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2 := by
  have he0 : 0 < e := by linarith only [he]
  have hp0 : 0 < p := lt_of_lt_of_le he0 hep
  have hlog : Real.log 2 ≤ (347 / 500 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hratio : Real.log 2 / p ≤ (347 / 500 : ℝ) / e := by
    apply (div_le_div_iff₀ hp0 he0).2
    have hm := mul_le_mul_of_nonneg_right hlog he0.le
    have hp := mul_le_mul_of_nonneg_left hep (by norm_num : (0 : ℝ) ≤ 347 / 500)
    linarith only [hm, hp]
  have hu : 0 ≤ (1 : ℝ) / e := one_div_nonneg.mpr he0.le
  have huU : (1 : ℝ) / e ≤ 10 / 27 := (div_le_iff₀ he0).2 (by linarith only [he])
  have hm := exp_small_quadratic hu huU
  have hk : (2 : ℝ) ^ (1 / p) ≤ Real.exp ((347 / 500 : ℝ) * (1 / e)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    simpa only [mul_one_div] using hratio
  refine hk.trans ?_
  convert! hm using 1 <;> field_simp [he0.ne'] <;> ring

end HlawkaSchatten.AboveExponent
