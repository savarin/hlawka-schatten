/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-!
# Exact rational-power fences

The generic rational-power lemmas are adapted from
`HlawkaSchatten.BelowExponent.Bulk`, without importing its threshold or tables.
The Boolean fence certifies every real member of its input interval.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.RationalPower

open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval

/-- Raising a nonnegative rational power to its positive denominator. -/
theorem rpow_natFraction_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (x ^ ((m : ℝ) / (n : ℝ))) ^ n = x ^ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.rpow_natCast (x ^ ((m : ℝ) / (n : ℝ))) n, ← Real.rpow_mul hx,
    div_mul_cancel₀ _ hn', Real.rpow_natCast]

/-- Upper rational-power comparison, including zero base and zero numerator. -/
theorem rpow_natFraction_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n : ℕ} (hn : 0 < n) :
    x ^ ((m : ℝ) / (n : ℝ)) ≤ y ↔ x ^ m ≤ y ^ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_iff (Real.rpow_nonneg hx ((m : ℝ) / (n : ℝ))) hy hn'
  rw [Real.rpow_natCast, Real.rpow_natCast, rpow_natFraction_pow hx m hn] at h
  exact h.symm

/-- Lower rational-power comparison with the same nonnegative-base guards. -/
theorem le_rpow_natFraction_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n : ℕ} (hn : 0 < n) :
    y ≤ x ^ ((m : ℝ) / (n : ℝ)) ↔ y ^ n ≤ x ^ m := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_iff hy (Real.rpow_nonneg hx ((m : ℝ) / (n : ℝ))) hn'
  rw [Real.rpow_natCast, Real.rpow_natCast, rpow_natFraction_pow hx m hn] at h
  exact h.symm

/-- Clear positive encoding denominators for an upper rational-power fence. -/
theorem natRat_rpow_le_iff {a b c d m n : ℕ} (hb : 0 < b) (hd : 0 < d) (hn : 0 < n) :
    ((a : ℝ) / (b : ℝ)) ^ ((m : ℝ) / (n : ℝ)) ≤ (c : ℝ) / (d : ℝ) ↔
      a ^ m * d ^ n ≤ c ^ n * b ^ m := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [rpow_natFraction_le_iff (by positivity) (by positivity) hn, div_pow, div_pow,
    div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)]
  norm_cast

/-- Clear the same positive denominators for a lower rational-power fence. -/
theorem le_natRat_rpow_iff {a b c d m n : ℕ} (hb : 0 < b) (hd : 0 < d) (hn : 0 < n) :
    (c : ℝ) / (d : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ ((m : ℝ) / (n : ℝ)) ↔
      c ^ n * b ^ m ≤ a ^ m * d ^ n := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [le_rpow_natFraction_iff (by positivity) (by positivity) hn, div_pow, div_pow,
    div_le_div_iff₀ (pow_pos hd' n) (pow_pos hb' m)]
  norm_cast

/-- The exponent direction reverses when the nonnegative base is below one. -/
theorem rpow_exponent_bounds {x q lo hi : ℝ} (hx : 0 ≤ x) (hlo₀ : 0 ≤ lo)
    (hlo : lo ≤ q) (hhi : q ≤ hi) :
    (if x ≤ 1 then x ^ hi else x ^ lo) ≤ x ^ q ∧
      x ^ q ≤ (if x ≤ 1 then x ^ lo else x ^ hi) := by
  by_cases hx₁ : x ≤ 1
  · simp only [ite_eq_left hx₁]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge' hx hx₁ (hlo₀.trans hlo) hhi,
      Real.rpow_le_rpow_of_exponent_ge' hx hx₁ hlo₀ hlo⟩
  · simp only [ite_eq_right hx₁]
    have hx' : 1 ≤ x := (lt_of_not_ge hx₁).le
    exact ⟨Real.rpow_le_rpow_of_exponent_le hx' hlo,
      Real.rpow_le_rpow_of_exponent_le hx' hhi⟩

/-- Every domain and order guard belongs to the exact closed fence. -/
def rootFence (I : RatBounds) (m n : ℕ) (L U : ℚ) : Bool :=
  decide (I.lo ≤ I.hi ∧ 0 ≤ I.lo ∧ 0 < n ∧ 0 ≤ L ∧ L ≤ U ∧
    L ^ n ≤ I.lo ^ m ∧ I.hi ^ m ≤ U ^ n)

@[simp] theorem rootFence_eq_true (I : RatBounds) (m n : ℕ) (L U : ℚ) :
    rootFence I m n L U = true ↔
      Valid I ∧ 0 ≤ I.lo ∧ 0 < n ∧ 0 ≤ L ∧ L ≤ U ∧
        L ^ n ≤ I.lo ^ m ∧ I.hi ^ m ≤ U ^ n := by
  simp only [rootFence, Valid, decide_eq_true_eq]

/-- A true fence gives an ordered output interval, independently of any real member. -/
theorem rootFence_valid {I : RatBounds} {m n : ℕ} {L U : ℚ}
    (h : rootFence I m n L U = true) : Valid (⟨L, U⟩ : RatBounds) := by
  exact ((rootFence_eq_true I m n L U).mp h).2.2.2.2.1

/-- A true rational fence contains the rational power of every actual real input. -/
theorem rootFence_sound {I : RatBounds} {m n : ℕ} {L U : ℚ}
    (h : rootFence I m n L U = true) {x : ℝ} (hx : Contains I x) :
    Contains (⟨L, U⟩ : RatBounds) (x ^ ((m : ℝ) / (n : ℝ))) := by
  rcases (rootFence_eq_true I m n L U).mp h with
    ⟨_hI, hlo, hn, hL, hLU, hLower, hUpper⟩
  have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
  have hx₀ : 0 ≤ x := hlo'.trans hx.1
  have hL' : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hU' : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL.trans hLU
  have hLower' : (L : ℝ) ^ n ≤ (I.lo : ℝ) ^ m := by exact_mod_cast hLower
  have hUpper' : (I.hi : ℝ) ^ m ≤ (U : ℝ) ^ n := by exact_mod_cast hUpper
  refine ⟨(le_rpow_natFraction_iff hx₀ hL' hn).mpr ?_,
    (rpow_natFraction_le_iff hx₀ hU' hn).mpr ?_⟩
  · exact hLower'.trans (pow_le_pow_left₀ hlo' hx.1 m)
  · exact (pow_le_pow_left₀ hx₀ hx.2 m).trans hUpper'

end HlawkaSchatten.AboveExponent.Checks.RationalPower
