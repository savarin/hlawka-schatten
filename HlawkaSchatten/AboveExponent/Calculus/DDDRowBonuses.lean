/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! # Original unweighted and discounted angular-row bonuses -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open scoped BigOperators

/-- The original unit row pays its plain bonus without an occupancy or length-floor assumption. -/
theorem unit_row_unweighted_power_lower (z y : Fin 3 → ℝ) (q : ℝ)
    (hz : ∀ i,z i ≤ 1) (hy : ∀ i,0 ≤ y i) (hmass : (∑ i,z i*y i^q)=1) :
    1 ≤ ∑ i,y i^q := by
  calc
    1 = ∑ i,z i*y i^q := hmass.symm
    _ ≤ ∑ i,y i^q := Finset.sum_le_sum fun i _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz i) (Real.rpow_nonneg (hy i) q)

/-- The exact original two-capped/one-plain discounted row test is a unit-mass consequence. -/
theorem unit_row_discounted_power_lower (z y : Fin 3 → ℝ) (q beta : ℝ)
    (hz0 : ∀ i,0 ≤ z i) (hz1 : ∀ i,z i ≤ 1) (hy : ∀ i,0 ≤ y i)
    (hmass : (∑ i,z i*y i^q)=1) (hbeta : z 2 ≤ beta) :
    1 ≤ min 1 (y 0^q)+min 1 (y 1^q)+beta*y 2^q := by
  have hterm (j : Fin 3) : z j*y j^q ≤ 1 := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => z i*y i^q)
      (fun i _ => mul_nonneg (hz0 i) (Real.rpow_nonneg (hy i) q)) (Finset.mem_univ j)
    simpa only [hmass] using h
  have h0 : z 0*y 0^q ≤ min 1 (y 0^q) := le_min (hterm 0)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz1 0) (Real.rpow_nonneg (hy 0) q))
  have h1 : z 1*y 1^q ≤ min 1 (y 1^q) := le_min (hterm 1)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz1 1) (Real.rpow_nonneg (hy 1) q))
  have h2 := mul_le_mul_of_nonneg_right hbeta (Real.rpow_nonneg (hy 2) q)
  rw [Fin.sum_univ_three] at hmass
  linarith only [hmass,h0,h1,h2]

end HlawkaSchatten.AboveExponent
