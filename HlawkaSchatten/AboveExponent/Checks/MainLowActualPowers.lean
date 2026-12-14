/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowScalarFunctional
public import HlawkaSchatten.AboveExponent.Calculus.LowActualExponent

/-!
# Actual angular powers in the original LOW scalar functional

The identities retain zero coordinates. No smoothness away from an axis
or substitute angular profile is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original angular substitution reconstructs both actual primal powers, even at zero. -/
theorem low_actual_power_reconstruction {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (x ^ s) ^ (1 / s) = x ∧ (x ^ s) ^ (1 + 1 / s) = x ^ (s + 1) := by
  constructor
  · rw [← Real.rpow_mul hx, mul_one_div_cancel hs.ne', Real.rpow_one]
  · rw [← Real.rpow_mul hx]
    congr 1
    field_simp [hs.ne']
    <;> ring

/-- The original affine scalar penalty is exactly the actual one-sided angular multiplier. -/
theorem low_actual_scalar_penalty {s : ℝ} (hs : 0 < s) (d : ℝ) (j : Fin 4) :
    lowPenaltyAlpha d j * (1 / s) + lowPenaltyBeta d j =
      (if j = 0 then lowTrialLine (1 / s) else 2 - lowTrialLine (1 / s)) * (d / s) := by
  by_cases hj : j = 0 <;> simp only [lowPenaltyAlpha, lowPenaltyBeta, hj, ite_true, ite_false]
    <;> unfold lowTrialLine <;> field_simp [hs.ne'] <;> ring

/-- At the actual exponent the scalar functional is exactly primal score minus its original penalty. -/
theorem LowParameters.scalar_actual_value (P : LowParameters) {s x : ℝ}
    (hs : 0 < s) (hx : 0 ≤ x) (i : Fin 3) (d : ℝ) (j : Fin 4) :
    P.scalarFunctional (1 / s) i d j (x ^ s) =
      (P.C j i : ℝ) * x -
        ((if j = 0 then lowTrialLine (1 / s) else 2 - lowTrialLine (1 / s)) *
          (d / s)) * x ^ s + (P.e j : ℝ) * min 1 (x ^ (s + 1)) := by
  have hp := low_actual_power_reconstruction hs hx
  simp only [LowParameters.scalarFunctional, hp.1, hp.2, low_actual_scalar_penalty hs]

end HlawkaSchatten.AboveExponent.Checks.MainLow
