/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Original power tools for the two short physical columns

Bernoulli applies also to total ratios above one. The mixed power
domains retain the same negative diagonal, including every zero case.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The tangent inequality at one is valid for every nonnegative total or input ratio. -/
theorem corner_rpow_deficit {s u : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) :
    1 - u ^ s ≤ s * (1 - u) := by
  have h := one_add_mul_self_le_rpow_one_add (by linarith only [hu] : -1 ≤ u - 1) hs
  rw [add_sub_cancel] at h
  nlinarith only [h]

/-- The original two-point Holder coefficient is at least one on the whole range s>1. -/
theorem corner_holder_coefficient_ge_one {s : ℝ} (hs : 1 < s) :
    1 ≤ (2 : ℝ) ^ (1 - 1 / s) := by
  have hi : 1 / s ≤ 1 := (div_le_one (zero_lt_one.trans hs)).mpr hs.le
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (sub_nonneg.mpr hi)
  simpa only [Real.rpow_zero] using hp

/-- Two actual nonnegative entries within one s-power budget have the original Holder sum bound. -/
theorem corner_two_term_holder {s a b Q : ℝ} (hs : 1 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hbudget : a ^ s + b ^ s ≤ Q ^ s) :
    a + b ≤ (2 : ℝ) ^ (1 - 1 / s) * Q := by
  let r := s / (s - 1)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hconj : s.HolderConjugate r := .conjExponent hs
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ (![a, b] : Fin 2 → ℝ)
    (![1, 1] : Fin 2 → ℝ) hconj
  have hh' : a + b ≤ (a ^ s + b ^ s) ^ (1 / s) * (2 : ℝ) ^ (1 / r) := by
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      show (1 : ℝ) + 1 = 2 by norm_num] using hh
  have hroot := Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hbudget (one_div_pos.mpr hs0).le
  rw [← Real.rpow_mul hQ, mul_one_div_cancel hs0.ne', Real.rpow_one] at hroot
  have he : 1 / r = 1 - 1 / s := by
    dsimp only [r]
    field_simp [hs0.ne', (sub_pos.mpr hs).ne'] <;> ring
  rw [he] at hh'
  exact (hh'.trans (mul_le_mul_of_nonneg_right hroot (Real.rpow_pos_of_pos (by norm_num) _).le)).trans_eq
    (mul_comm _ _)

/-- The all-positive four-term budget bounds every original short-column entry. -/
theorem corner_positive_power_domains {s X Z z h Q : ℝ} (hs : 0 < s)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h) (hQ : 0 ≤ Q)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s + h ^ s) :
    X ≤ Q ∧ Z ≤ Q ∧ z ≤ Q ∧ h ≤ Q := by
  have hXp := Real.rpow_nonneg hX s
  have hZp := Real.rpow_nonneg hZ s
  have hzp := Real.rpow_nonneg hz s
  have hhp := Real.rpow_nonneg hh s
  refine ⟨(Real.rpow_le_rpow_iff hX hQ hs).mp ?_, (Real.rpow_le_rpow_iff hZ hQ hs).mp ?_,
    (Real.rpow_le_rpow_iff hz hQ hs).mp ?_, (Real.rpow_le_rpow_iff hh hQ hs).mp ?_⟩ <;>
    linarith only [hbudget, hXp, hZp, hzp, hhp]

/-- Retaining the mixed negative diagonal still bounds every original short-column entry. -/
theorem corner_mixed_power_domains {s X Z z h Q : ℝ} (hs : 0 < s)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h) (hQ : 0 ≤ Q)
    (hhZ : h ≤ Z) (hhz : h ≤ z)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s - h ^ s) :
    X ≤ Q ∧ Z ≤ Q ∧ z ≤ Q ∧ h ≤ Q := by
  have hXp := Real.rpow_nonneg hX s
  have hZp := Real.rpow_nonneg hZ s
  have hzp := Real.rpow_nonneg hz s
  have hhpZ := Real.rpow_le_rpow hh hhZ hs.le
  have hhpz := Real.rpow_le_rpow hh hhz hs.le
  have hXQ : X ≤ Q := (Real.rpow_le_rpow_iff hX hQ hs).mp (by linarith only [hbudget, hhpZ, hzp])
  have hZQ : Z ≤ Q := (Real.rpow_le_rpow_iff hZ hQ hs).mp (by linarith only [hbudget, hhpz, hXp])
  have hzQ : z ≤ Q := (Real.rpow_le_rpow_iff hz hQ hs).mp (by linarith only [hbudget, hhpZ, hXp])
  exact ⟨hXQ, hZQ, hzQ, hhZ.trans hZQ⟩

end HlawkaSchatten.AboveExponent
