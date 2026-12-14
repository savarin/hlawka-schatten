/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Original one-sided angular parameter change

The unprimed budget stays at the actual sharp exponent and reciprocal.
No stationarity at the larger trial reciprocal is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original primed angular excess has its exact same-budget formula. -/
theorem angular_parameter_excess_identity {ell ell' y z r : ℝ} (hell : ell < 2)
    (hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * r) :
    ell' * y + (2 - ell') * z - (2 + (2 - ell') * r) =
      2 * (ell' - ell) * (y - 1) / (2 - ell) := by
  have hA : 2 - ell ≠ 0 := (sub_pos.mpr hell).ne'
  apply (eq_div_iff hA).mpr
  have hh := congrArg (fun v : ℝ => (2 - ell') * v) hbudget
  nlinarith only [hh]

/-- The original T endpoint contributes nonpositive primed excess, without a multiplier cap. -/
theorem angular_parameter_excess_nonpos {ell ell' y z r D : ℝ} (hell : ell < 2)
    (hprime : ell ≤ ell') (hy : y ≤ 1) (hD : 0 ≤ D)
    (hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * r) :
    D * (ell' * y + (2 - ell') * z - (2 + (2 - ell') * r)) ≤ 0 := by
  rw [angular_parameter_excess_identity hell hbudget]
  exact mul_nonpos_of_nonneg_of_nonpos hD (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sub_nonneg.mpr hprime))
      (sub_nonpos.mpr hy)) (sub_pos.mpr hell).le)

/-- The original capped D multiplier pays exactly its own share of the one-sided correction. -/
theorem angular_parameter_excess_capped {s ell ell' y z r D : ℝ} (hs : 0 < s)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1) (hprime : ell ≤ ell')
    (hy : y ≤ 1 / ell) (hD : D ∈ Set.Icc (0 : ℝ) (1 / s))
    (hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * r) :
    D * (ell' * y + (2 - ell') * z - (2 + (2 - ell') * r)) ≤
      (ell' - ell) * (2 * (1 - ell) / (s * (2 - ell) * ell)) := by
  have hA : 0 < 2 - ell := by linarith only [hell.2]
  have hInv : 0 ≤ 1 / ell - 1 := by
    have hh := (one_lt_div hell.1).mpr hell.2
    linarith only [hh]
  have h1 := mul_le_mul_of_nonneg_left (show y - 1 ≤ 1 / ell - 1 by linarith only [hy]) hD.1
  have h2 := mul_le_mul_of_nonneg_right hD.2 hInv
  have hsmall : D * (y - 1) ≤ (1 - ell) / (s * ell) := by
    have he : (1 / s) * (1 / ell - 1) = (1 - ell) / (s * ell) := by
      field_simp [hs.ne', hell.1.ne']
      <;> ring
    exact h1.trans (h2.trans_eq he)
  have hcoef : 0 ≤ 2 * (ell' - ell) / (2 - ell) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsmall hcoef
  rw [angular_parameter_excess_identity (by linarith only [hell.2] : ell < 2) hbudget]
  convert! hscaled using 1 <;> field_simp [hA.ne', hs.ne', hell.1.ne'] <;> ring

end HlawkaSchatten.AboveExponent
