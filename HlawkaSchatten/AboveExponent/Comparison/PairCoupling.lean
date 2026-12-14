/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.Costs
public import Mathlib.Tactic.FieldSimp

/-! # Coupling the actual pair product bounds to the positive input energy

The reverse defect may vanish. No division by a reverse defect or an
error is used; the original shared quadratic coefficient is retained.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- A pair product estimate bounds the excess without excluding zero reverse defect or zero error. -/
theorem pair_excess_le {A B Z K theta : ℝ} (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hK : 0 ≤ K) (htheta : 0 < theta) (hproduct : A ^ 2 ≤ K * B * Z) :
    A - theta * B ≤ K / (4 * theta) * Z := by
  let C := K / (4 * theta) * Z
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hK (by linarith only [htheta])) hZ
  have hidentity : 4 * theta * B * C = K * B * Z := by
    dsimp only [C]
    field_simp [htheta.ne']
    <;> ring
  have hs : A ^ 2 ≤ (theta * B + C) ^ 2 := by
    nlinarith only [hproduct, hidentity, sq_nonneg (theta * B - C)]
  have hsum : 0 ≤ theta * B + C := add_nonneg (mul_nonneg htheta.le hB) hC
  have habs : |A| ≤ theta * B + C :=
    (sq_le_sq₀ (abs_nonneg A) hsum).mp (by simpa only [sq_abs] using hs)
  have hh := (le_abs_self A).trans habs
  linarith only [hh]

/-- The original common coefficient pays the sum of all three pair excesses. -/
theorem comparison_energy_coupling (A B Z : Fin 3 → ℝ) {K theta Z0 E : ℝ}
    (hB : ∀ i, 0 ≤ B i) (hZ : ∀ i, 0 ≤ Z i) (hK : 0 ≤ K) (htheta : 0 < theta)
    (hproduct : ∀ i, A i ^ 2 ≤ K * B i * Z i)
    (hKbound : K ≤ 4 * theta * Z0) (henergy : Z0 * (∑ i, Z i) ≤ E) :
    0 ≤ E - (∑ i, (A i - theta * B i)) := by
  have hcoef : K / (4 * theta) ≤ Z0 :=
    (div_le_iff₀ (show 0 < 4 * theta by linarith only [htheta])).2 (by nlinarith only [hKbound])
  have hsum : (∑ i, (A i - theta * B i)) ≤ Z0 * (∑ i, Z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (pair_excess_le (hB i) (hZ i) hK htheta (hproduct i)).trans
      (mul_le_mul_of_nonneg_right hcoef (hZ i))
  linarith only [hsum, henergy]

end HlawkaSchatten.AboveExponent
