/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.DiagonalConstruction.NormHessian
public import HlawkaSchatten.AboveExponent.Calculus.SignedPower

/-!
# Directional norm Hessians for real exponents above two

Ported from `DiagonalConstruction.ScalarCentreHessian` at commit
`60e277b77d7a55d0ccd285ee4b17c51588e99ad9` (source SHA-256 `110c613f`).
Only neutral names, namespace, local imports and this provenance note change.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus

open HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The first-order power form has its expected derivative for every `p > 2`. -/
theorem hasDerivAt_powerPair_line {p : ℝ} (hp : 2 < p)
    (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => powerPair p (v + s • h) h)
      ((p - 1) * powerQuad p (v + t • h) h) t := by
  have hi (i : ι) := ((hasDerivAt_signedPowerSlope hp
    (v i + t * h i)).comp t
    (((hasDerivAt_id t).mul_const (h i)).const_add (v i))).mul_const (h i)
  simpa only [powerPair, powerQuad, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, pow_two, mul_assoc, Function.comp_def, id_eq, one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)

/-- The norm slope has the existing residual Hessian at every nonzero vector. -/
theorem hasDerivAt_normSlope_line {p : ℝ} (hp : 2 < p)
    (v h : ι → ℝ) (t : ℝ) (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ => normSlope p (v + s • h) h)
      (normHessian p (v + t • h) h) t := by
  have hp0 : 0 < p := by linarith
  have hS := powerSum_pos hp0 hv
  have hh := ((hasDerivAt_powerSum_line (by linarith) v h t).rpow_const
    (p := 1 / p - 1) (Or.inl hS.ne')).mul
      (hasDerivAt_powerPair_line hp v h t)
  have hpow : powerSum p (v + t • h) ^ (1 / p - 1 - 1) =
      powerSum p (v + t • h) ^ (1 / p - 1) / powerSum p (v + t • h) := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have he : (p * powerPair p (v + t • h) h * (1 / p - 1) *
      powerSum p (v + t • h) ^ (1 / p - 1 - 1)) * powerPair p (v + t • h) h +
      powerSum p (v + t • h) ^ (1 / p - 1) *
        ((p - 1) * powerQuad p (v + t • h) h) =
      normHessian p (v + t • h) h := by
    rw [normHessian, powerResidual_radial hp _ _ hv, hpow]
    field_simp
    ring
  rwa [he] at hh

end HlawkaSchatten.AboveExponent.Calculus
