/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.SignedPower
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Exact second-order integral identities along a real affine path

Ported from `DiagonalConstruction.ScalarCentreIntegralTaylor` at commit
`60e277b77d7a55d0ccd285ee4b17c51588e99ad9` (source SHA-256 `9c71ea2b`).
Only neutral names, namespace, local imports and this provenance note change.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus

open Set
open scoped ContDiff

/-- Degree-one Taylor remainder on the fixed unit interval. -/
theorem taylor_one_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    f 1 = f 0 + deriv f 0 +
      ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) t := by
  have hs : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have ht := taylor_integral_remainder (f := f) (n := 1)
    (x₀ := 0) (x := 1) hf.contDiffOn
  have hpoly : taylorWithinEval f 1 (uIcc (0 : ℝ) 1) 0 1 =
      f 0 + deriv f 0 := by
    rw [taylorWithinEval_succ f 0, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv hs
      (hf.contDiffAt.of_le (by norm_num)) (by norm_num)]
    simp [iteratedDeriv_one]
  have hi : (∫ t in (0 : ℝ)..1,
        ((1 - t) ^ (1 : ℕ) / (1 : ℕ).factorial) •
          iteratedDerivWithin 2 f (uIcc (0 : ℝ) 1) t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hf.contDiffAt ht]
    simp [iteratedDeriv_succ, smul_eq_mul]
  rw [hpoly, hi] at ht
  linarith

/-- Exact signed-power integral remainder, with no nonzero or sign assumption. -/
theorem abs_rpow_integral_identity {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |a + b| ^ p = |a| ^ p + p * |a| ^ (p - 2) * a * b +
      p * (p - 1) * b ^ 2 *
        ∫ t in (0 : ℝ)..1, (1 - t) * |a + t * b| ^ (p - 2) := by
  let f : ℝ → ℝ := fun t => |a + t * b| ^ p
  have hf : ContDiff ℝ 2 f :=
    (contDiff_two_abs_rpow hp).comp
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hd : deriv f = fun t => p * (|a + t * b| ^ (p - 2) * (a + t * b)) * b := by
    funext t
    have hh := (hasDerivAt_abs_rpow (a + t * b) (by linarith : 1 < p)).comp t
      (((hasDerivAt_id t).mul_const b).const_add a)
    simpa only [f, Function.comp_def, id_eq, one_mul, mul_assoc] using hh.deriv
  have hd2 : deriv (deriv f) =
      fun t => p * (p - 1) * |a + t * b| ^ (p - 2) * b ^ 2 := by
    rw [hd]
    funext t
    have hh := (((hasDerivAt_signedPowerSlope hp (a + t * b)).comp t
      (((hasDerivAt_id t).mul_const b).const_add a)).const_mul p).mul_const b
    convert! hh.deriv using 1; ring
  have ht := taylor_one_integral hf
  rw [hd2, hd] at ht
  have hi : (∫ t in (0 : ℝ)..1,
        (1 - t) * (p * (p - 1) * |a + t * b| ^ (p - 2) * b ^ 2)) =
      p * (p - 1) * b ^ 2 *
        ∫ t in (0 : ℝ)..1, (1 - t) * |a + t * b| ^ (p - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hi] at ht
  simpa only [f, zero_mul, one_mul, add_zero, mul_assoc] using ht

end HlawkaSchatten.AboveExponent.Calculus
