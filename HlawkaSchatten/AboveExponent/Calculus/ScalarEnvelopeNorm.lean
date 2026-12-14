/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.ScalarEnvelopeExponent
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-!
# Original two-point envelope normalization

The existing weighted envelope is exactly the normalized actual
finite two-point norm. Positive scaling is paid explicitly.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction

/-- The original scalar envelope equals the normalized two-coordinate norm. -/
theorem scalarEnvelopeRoot_eq_two_point_norm {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    scalarEnvelopeRoot p x = lpNorm p (![1, x] : Fin 2 → ℝ) / (2 : ℝ) ^ (1 / p) := by
  have hn : lpNorm p (![1, x] : Fin 2 → ℝ) = (1 + x ^ p) ^ (1 / p) := by
    simp [lpNorm, Fin.sum_univ_two, Real.norm_eq_abs, abs_of_nonneg hx]
  rw [scalarEnvelopeRoot, hn,
    Real.div_rpow (by positivity : 0 ≤ 1 + x ^ p) (by norm_num : (0 : ℝ) ≤ 2)]

/-- The original inverse-input envelope scales to the actual pair(S,1) at the same exponent. -/
theorem scalarEnvelopeRoot_scaled_inverse {p S : ℝ} (hp : 0 < p) (hS : 0 < S) :
    S * scalarEnvelopeRoot p (1 / S) = lpNorm p (![S, 1] : Fin 2 → ℝ) / (2 : ℝ) ^ (1 / p) := by
  have hv : S • (![1, 1 / S] : Fin 2 → ℝ) = (![S, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hS.ne']
  have hn := lpNorm_smul hp S (![1, 1 / S] : Fin 2 → ℝ)
  rw [hv, abs_of_pos hS] at hn
  rw [scalarEnvelopeRoot_eq_two_point_norm hp (one_div_pos.mpr hS).le]
  have he := congrArg (fun z : ℝ => z / (2 : ℝ) ^ (1 / p)) hn.symm
  convert! he using 1 <;> ring

end HlawkaSchatten.AboveExponent
