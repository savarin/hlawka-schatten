/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairEndpointGuard
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointGuards
public import Mathlib.Data.Rat.Cast.Order

/-! # Real soundness of every original checked rational endpoint guard -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointFinal

/-- A successful original rational row pays the actual real denominator and slope inequalities. -/
theorem endpointGuardCheck_sound (row : ℕ × ℚ × ℚ) (hc : endpointGuardCheck row = true)
    {p r : ℝ} (hep : (row.2.1 : ℝ) ≤ p) (hr : 0 ≤ r) (hrU : r ≤ (row.2.2 : ℝ)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) < 11 * (p - 2) / 20 := by
  rcases row with ⟨j,e,rUpper⟩
  let k : ℚ := 1 + (347 / 500 : ℚ) / e + (53 / 200 : ℚ) / e ^ 2
  let w : ℚ := if e < 13 / 4 then 24 / 25 else 49 / 50
  have h : (27 / 10 : ℚ) ≤ e ∧ e ≤ 17 / 4 ∧ 0 < k * rUpper ∧ k * rUpper < 3 / 10 ∧
      k * rUpper < (11 / 20 : ℚ) * (e - 2) * w * (3 / 10 - k * rUpper) := by
    exact of_decide_eq_true hc
  have hk : (k : ℝ) = 1 + (347 / 500 : ℝ) / (e : ℝ) + (53 / 200 : ℝ) / (e : ℝ) ^ 2 := by
    norm_num [k]
  have hw : (w : ℝ) = if (e : ℝ) < 13 / 4 then (24 / 25 : ℝ) else 49 / 50 := by
    by_cases he : e < 13 / 4
    · have he' : (e : ℝ) < 13 / 4 := by
        have hcast : (e : ℝ) < ((13 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr he
        norm_num at hcast ⊢
        exact hcast
      norm_num [w, he, he']
    · have he' : ¬ (e : ℝ) < 13 / 4 := by
        have hcast : ((13 / 4 : ℚ) : ℝ) ≤ (e : ℝ) := Rat.cast_le.mpr (le_of_not_gt he)
        norm_num at hcast
        exact not_lt_of_ge hcast
      norm_num [w, he, he']
  have he : (27 / 10 : ℝ) ≤ (e : ℝ) := by
    have hcast : ((27 / 10 : ℚ) : ℝ) ≤ (e : ℝ) := Rat.cast_le.mpr h.1
    norm_num at hcast ⊢
    exact hcast
  have ht : (0 : ℝ) < (k : ℝ) * (rUpper : ℝ) := by exact_mod_cast h.2.2.1
  have htQ : (k : ℝ) * (rUpper : ℝ) < (3 / 10 : ℝ) := by
    have hcast : ((k * rUpper : ℚ) : ℝ) < ((3 / 10 : ℚ) : ℝ) := Rat.cast_lt.mpr h.2.2.2.1
    push_cast at hcast
    norm_num at hcast ⊢
    exact hcast
  have hg : (k : ℝ) * (rUpper : ℝ) < (11 / 20 : ℝ) * ((e : ℝ) - 2) * (w : ℝ) *
      (3 / 10 - (k : ℝ) * (rUpper : ℝ)) := by
    have hcast : ((k * rUpper : ℚ) : ℝ) <
        (((11 / 20 : ℚ) * (e - 2) * w * (3 / 10 - k * rUpper) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr h.2.2.2.2
    push_cast at hcast
    norm_num at hcast ⊢
    exact hcast
  rw [hk] at ht htQ
  rw [hk, hw] at hg
  exact largePair_endpoint_guard_to_real he hep hr hrU ht htQ hg

/-- All 309 original rows discharge their real guard on the entire closed input frame. -/
theorem all_endpoint_guards_sound (row : ℕ × ℚ × ℚ) (hrow : row ∈ guardRows)
    {p r : ℝ} (hep : (row.2.1 : ℝ) ≤ p) (hr : 0 ≤ r) (hrU : r ≤ (row.2.2 : ℝ)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) < 11 * (p - 2) / 20 := by
  exact endpointGuardCheck_sound row (List.all_eq_true.mp all_endpoint_guards row hrow) hep hr hrU

end HlawkaSchatten.AboveExponent.Checks.EndpointFinal
