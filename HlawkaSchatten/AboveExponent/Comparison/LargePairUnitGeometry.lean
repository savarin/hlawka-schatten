/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairAngularEnvelope
public import Mathlib.Analysis.MeanInequalities
public import HlawkaSchatten.ScalarBregman

/-! # Signed two-coordinate unit geometry for the large-pair chart -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus

private theorem two_sum_le {t a b : ℝ} (ht : 1 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a ^ t + b ^ t = 1) : a + b ≤ (2 : ℝ) ^ (1 - 1 / t) := by
  have hconj : t.HolderConjugate (t / (t - 1)) := .conjExponent ht
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ (![a,b] : Fin 2 → ℝ)
    (![1,1] : Fin 2 → ℝ) hconj
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, abs_one,
    Real.one_rpow, mul_one, hunit, one_mul] at hh
  have hexp : 1 / (t / (t - 1)) = 1 - 1 / t := by
    field_simp [show t ≠ 0 by linarith only [ht], show t - 1 ≠ 0 by linarith only [ht]]
    <;> ring
  rw [hexp] at hh
  convert! hh using 1 <;> norm_num

private theorem abs_gradient {p x : ℝ} (hp : 1 < p) : |powerGradient p x| = |x| ^ (p - 1) := by
  rw [powerGradient, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_add_one' (abs_nonneg x) (show p - 2 + 1 ≠ 0 by linarith only [hp])]
  congr 1
  ring

private theorem scalar_unit_powers {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ p ≤ a ^ (2 : ℕ) ∧ a ^ (2 * (p - 1)) ≤ a ^ p := by
  by_cases ha0 : a = 0
  · subst a
    rw [Real.zero_rpow (show p ≠ 0 by linarith only [hp]), zero_pow (by decide),
      Real.zero_rpow (show 2 * (p - 1) ≠ 0 by linarith only [hp])]
    exact ⟨le_rfl, le_rfl⟩
  · have haP : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    constructor
    · convert! Real.rpow_le_rpow_of_exponent_ge haP ha1 hp using 1 <;> norm_num
    · exact Real.rpow_le_rpow_of_exponent_ge haP ha1 (by linarith only [hp])

/-- All signed off-axis unit rows satisfy the two Holder bounds and both Euclidean comparisons. -/
theorem largePair_unit_offaxis {p x y : ℝ} (hp : 2 ≤ p)
    (hunit : |x| ^ p + |y| ^ p = 1) :
    |x + y| ≤ 2 / (2 : ℝ) ^ (1 / p) ∧
      powerGradient p x + powerGradient p y ≤ (2 : ℝ) ^ (1 / p) ∧
      1 ≤ x ^ 2 + y ^ 2 ∧ (powerGradient p x) ^ 2 + (powerGradient p y) ^ 2 ≤ 1 := by
  have hp1 : 1 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 0 < p - 1 := by linarith only [hp]
  have hx1 : |x| ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg x) zero_le_one hp0).1
    rw [Real.one_rpow]
    linarith only [hunit, Real.rpow_nonneg (abs_nonneg y) p]
  have hy1 : |y| ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg y) zero_le_one hp0).1
    rw [Real.one_rpow]
    linarith only [hunit, Real.rpow_nonneg (abs_nonneg x) p]
  have hsum := two_sum_le hp1 (abs_nonneg x) (abs_nonneg y) hunit
  have heta : (2 : ℝ) ^ (1 - 1 / p) = 2 / (2 : ℝ) ^ (1 / p) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [heta] at hsum
  let q := p / (p - 1)
  have hq : 1 < q := (one_lt_div hs).2 (by linarith)
  have hprod : (p - 1) * q = p := by dsimp only [q]; field_simp [hs.ne']
  have hqunit : (|x| ^ (p - 1)) ^ q + (|y| ^ (p - 1)) ^ q = 1 := by
    rw [← Real.rpow_mul (abs_nonneg x), ← Real.rpow_mul (abs_nonneg y), hprod]
    exact hunit
  have hgsum := two_sum_le hq (Real.rpow_nonneg (abs_nonneg x) _) (Real.rpow_nonneg (abs_nonneg y) _) hqunit
  have hqexp : 1 - 1 / q = 1 / p := by
    dsimp only [q]
    field_simp [hp0.ne', hs.ne']
    <;> ring
  rw [hqexp] at hgsum
  have hgrad : powerGradient p x + powerGradient p y ≤ (2 : ℝ) ^ (1 / p) := by
    rw [← abs_gradient hp1, ← abs_gradient hp1] at hgsum
    exact (add_le_add (le_abs_self _) (le_abs_self _)).trans hgsum
  have hxp := scalar_unit_powers hp (abs_nonneg x) hx1
  have hyp := scalar_unit_powers hp (abs_nonneg y) hy1
  have hxsq : (powerGradient p x) ^ 2 = |x| ^ (2 * (p - 1)) := by
    rw [← sq_abs, abs_gradient hp1, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
    congr 1
    ring
  have hysq : (powerGradient p y) ^ 2 = |y| ^ (2 * (p - 1)) := by
    rw [← sq_abs, abs_gradient hp1, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
    congr 1
    ring
  refine ⟨(abs_add_le x y).trans hsum, hgrad, ?_, ?_⟩
  · rw [sq_abs] at hxp hyp
    linarith only [hxp.1, hyp.1, hunit]
  · rw [hxsq, hysq]
    linarith only [hxp.2, hyp.2, hunit]

end HlawkaSchatten.AboveExponent
