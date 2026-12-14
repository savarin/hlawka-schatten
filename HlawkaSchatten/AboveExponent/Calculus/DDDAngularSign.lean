/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Foundation.CyclicBridge
public import Mathlib.Tactic

/-! # The quantitative common angular correction

The common head mass and Holder pairing give a strict five-halves
bound on the total row. The same multiplier may then be transported.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open scoped BigOperators

/-- The missing head mass pays at most one unit of the total row. -/
theorem ddd_missing_head_row_le_one {ell : ℝ} (hell : 0 < ell)
    (z y : Fin 3 → ℝ) (hz : ∀ i, z i ≤ 1)
    (hmass : 3 - ell ≤ ∑ i, z i) (hcharge : ∀ i, ell * y i ≤ 1) :
    (∑ i, (1 - z i) * y i) ≤ 1 := by
  have hpoint (i : Fin 3) : ell * ((1 - z i) * y i) ≤ 1 - z i := by
    have h := mul_le_mul_of_nonneg_left (hcharge i) (sub_nonneg.mpr (hz i))
    nlinarith only [h]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  have hrest : (∑ i : Fin 3, (1 - z i)) = 3 - ∑ i, z i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [← Finset.mul_sum, hrest] at hsum
  nlinarith only [hsum, hmass, hell]

/-- The explicit total-row reserve keeps the original quantitative power term. -/
theorem ddd_total_row_sum_le {p ell : ℝ} (hp : 0 < p) (hell : 0 < ell)
    (z y : Fin 3 → ℝ) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hmass : 3 - ell ≤ ∑ i, z i) (hcharge : ∀ i, ell * y i ≤ 1)
    (hsupport : (∑ i, z i * y i) ≤ (∑ i, z i) ^ (1 / p)) :
    (∑ i, y i) ≤ (3 : ℝ) ^ (1 / p) + 1 := by
  have hrest := ddd_missing_head_row_le_one hell z y hz1 hmass hcharge
  have hD0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz0 i
  have hD3 : (∑ i, z i) ≤ 3 := by
    have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hz1 i
    simpa using hh
  have hpower := Real.rpow_le_rpow hD0 hD3 (one_div_pos.mpr hp).le
  have he : (∑ i, y i) = (∑ i, z i * y i) + ∑ i, (1 - z i) * y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith only [he, hsupport, hrest, hpower]

/-- The threshold gives the strict bound needed by the peak proof. -/
theorem ddd_total_row_sum_lt_five_halves {p ell : ℝ} (hp : criticalExponent < p)
    (hell : 0 < ell) (z y : Fin 3 → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hmass : 3 - ell ≤ ∑ i, z i) (hcharge : ∀ i, ell * y i ≤ 1)
    (hsupport : (∑ i, z i * y i) ≤ (∑ i, z i) ^ (1 / p)) :
    (∑ i, y i) < 5 / 2 := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hsum := ddd_total_row_sum_le hp0 hell z y hz0 hz1 hmass hcharge hsupport
  have hroot := rpow_three_lt_three_halves hp
  linarith only [hsum, hroot]

/-- The summed angular correction has the required positive sign. -/
theorem ddd_common_angular_correction_pos {ell : ℝ} (hell : ell < 2)
    (y : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ)
    (hbudget : ∀ i, ell * y i + (2 - ell) * (∑ j, u j i) = 2)
    (hsum : (∑ i, y i) < 3) :
    0 < ∑ i, ((∑ j, u j i) - y i) := by
  have he : (2 - ell) * (∑ i, ((∑ j, u j i) - y i)) =
      2 * (3 - ∑ i, y i) := by
    calc
      _ = ∑ i, ((2 - ell) * (∑ j, u j i) - (2 - ell) * y i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (2 - 2 * y i) := by
        apply Finset.sum_congr rfl
        intro i _
        linarith only [hbudget i]
      _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hA : 0 < 2 - ell := sub_pos.mpr hell
  by_contra h
  have hbad := mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt h)
  nlinarith only [he, hbad, hsum]

end HlawkaSchatten.AboveExponent
