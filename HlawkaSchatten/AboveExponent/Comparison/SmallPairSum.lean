/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairScalar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A finite sum version of the signed small-pair estimate

The product form never divides by a vanishing reverse remainder.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus

/-- The original scalar small-pair coefficient controls the complete squared energy sum. -/
theorem sum_powerRemainder_small_pair_sq_le {ι : Type*} [Fintype ι]
    {p r q : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ q) :
    (∑ i, powerRemainder p (x i) r * (x i - r) ^ 2) ^ 2 ≤
      ((if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
        max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
          (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
           else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))) *
      (∑ i, powerRemainder p r (x i) * (x i - r) ^ 2) * ∑ i, (x i - r) ^ 2 := by
  classical
  let D : ℝ := (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
    max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
      (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
       else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))
  have hsum : (∑ i, (powerRemainder p (x i) r * (x i - r)) ^ 2) ≤
      D * ∑ i, powerRemainder p r (x i) * (x i - r) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _hi
    have h := mul_le_mul_of_nonneg_right (powerRemainder_small_pair_ratio hp hpU hr hq (hx i))
      (sq_nonneg (x i - r))
    dsimp [D]
    convert! h using 1 <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => powerRemainder p (x i) r * (x i - r)) (fun i => x i - r)
  have he : (∑ i, (powerRemainder p (x i) r * (x i - r)) * (x i - r)) =
      ∑ i, powerRemainder p (x i) r * (x i - r) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [he] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end HlawkaSchatten.AboveExponent
