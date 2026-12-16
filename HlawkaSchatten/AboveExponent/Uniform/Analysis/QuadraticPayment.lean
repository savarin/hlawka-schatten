/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

/-! Projected curvature prerequisites and coordinate payment, independently of a certificate layout. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

/-- Positivity of the other factors makes the discriminant test pay `k <= H` as well. -/
theorem discriminant_halfWeight {alpha k H g m : ℝ}
    (hk : 0 < k) (hg : g ≠ 0) (hm : 0 < m)
    (hpaid : alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m) : k ≤ H := by
  by_contra hnot
  have hneg : H - k < 0 := sub_neg.mpr (lt_of_not_ge hnot)
  have hf : 0 < 4 * k * g ^ 2 * m :=
    mul_pos (mul_pos (mul_pos (by norm_num) hk) (sq_pos_of_ne_zero hg)) hm
  have hp := mul_neg_of_neg_of_pos hneg hf
  have he : (H - k) * (4 * k * g ^ 2 * m) = 4 * k * (H - k) * g ^ 2 * m := by ring
  rw [he] at hp
  exact (not_le_of_gt hp) ((sq_nonneg alpha).trans hpaid)

theorem quadratic_coordinate_payment {ι : Type*} [Fintype ι]
    (c w e : ι → ℝ) (hpaid : ∀ i, c i ≤ w i) :
    (∑ i, c i * e i ^ 2) ≤ ∑ i, w i * e i ^ 2 :=
  Finset.sum_le_sum (fun i _hi => mul_le_mul_of_nonneg_right (hpaid i) (sq_nonneg (e i)))

/-- A projected weighted sum keeps its actual shift while stronger coordinate prices are paid. -/
theorem quadratic_projected_payment {ι : Type*} [Fintype ι]
    (c w X Y : ι → ℝ) {n k cost : ℝ}
    (hpaid : ∀ i, c i ≤ k * w i)
    (hbound : ∃ f : ℝ, k * (∑ i, w i * (n * (X i - Y i) - f * Y i) ^ 2) ≤ cost) :
    ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤ cost := by
  obtain ⟨f, hf⟩ := hbound
  refine ⟨f, ?_⟩
  have h := quadratic_coordinate_payment c (fun i => k * w i)
    (fun i => n * (X i - Y i) - f * Y i) hpaid
  simp_rw [mul_assoc] at h
  rw [← Finset.mul_sum] at h
  exact h.trans hf

end HlawkaSchatten.AboveExponent.Uniform
