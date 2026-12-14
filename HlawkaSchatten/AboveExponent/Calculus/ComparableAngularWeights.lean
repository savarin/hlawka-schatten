/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Original comparable angular-multiplier payment -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open scoped BigOperators

/-- Three nonnegative entries with original cap two and sum at most three have excess at most one. -/
theorem three_entry_positive_excess_le_one (y : Fin 3 → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hcap : ∀ i, y i ≤ 2) (hsum : (∑ i, y i) ≤ 3) :
    (∑ i, max (y i-1) 0) ≤ 1 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hc0 := hcap 0
  have hc1 := hcap 1
  have hc2 := hcap 2
  simp only [Fin.sum_univ_three] at hsum ⊢
  simp only [max_def]
  split_ifs <;> linarith

/-- The original comparable-weight argument keeps the entire positive-excess charge. -/
theorem comparable_angular_lower (y u : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu0 : ∀ i, r ≤ u i) (hu1 : ∀ i, u i ≤ (3/2)*r) :
    r*(3-(∑ i, y i))-(r/2)*(∑ i, max (y i-1) 0) ≤ ∑ i, u i*(1-y i) := by
  have hpoint (i : Fin 3) : r*(1-y i)-(r/2)*max (y i-1) 0 ≤ u i*(1-y i) := by
    by_cases hy : y i ≤ 1
    · rw [max_eq_right (sub_nonpos.mpr hy)]
      have hh := mul_le_mul_of_nonneg_right (hu0 i) (sub_nonneg.mpr hy)
      simpa only [mul_zero,sub_zero] using hh
    · rw [max_eq_left (by linarith only [hy] : 0 ≤ y i-1)]
      have hh := mul_le_mul_of_nonpos_right (hu1 i) (by linarith only [hy] : 1-y i ≤ 0)
      nlinarith only [hh]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  simpa using h

/-- Original peak inequality (P) includes zero minimum and all boundary entries. -/
theorem comparable_angular_nonneg (y u : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu0 : ∀ i, r ≤ u i) (hu1 : ∀ i, u i ≤ (3/2)*r)
    (hexcess : (∑ i,max (y i-1) 0) ≤ 1) (hsum : (∑ i,y i) ≤ 5/2) :
    0 ≤ ∑ i,u i*(1-y i) := by
  have h := comparable_angular_lower y u hr hu0 hu1
  have hp := mul_le_mul_of_nonneg_left hexcess (by positivity : 0 ≤ r/2)
  have hs := mul_le_mul_of_nonneg_left hsum hr
  nlinarith only [h,hp,hs]

end HlawkaSchatten.AboveExponent
