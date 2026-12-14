/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairHessian
public import HlawkaSchatten.AboveExponent.Calculus.IntegralTaylor

/-! # Exact norm Taylor integration on the anchored graph chart

The anchored coordinate prevents the affine path from vanishing, for
every real path parameter. Signed and zero off-axis coordinates are allowed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
open scoped ContDiff

/-- The full graph norm Taylor formula, with no regularity premise. -/
theorem lpNorm_graph_taylor {p : ℝ} (hp : 2 < p)
    (v h : Fin 3 → ℝ) (hv0 : v 0 = 1) (hh0 : h 0 = 0) :
    lpNorm p (v + h) - lpNorm p v - normSlope p v h =
      ∫ t in (0 : ℝ)..1, (1 - t) * normHessian p (v + t • h) h := by
  let f : ℝ → ℝ := fun t => lpNorm p (v + t • h)
  have hne (t : ℝ) : v + t • h ≠ 0 := by
    intro he
    have he0 := congrFun he 0
    simpa [hv0, hh0] using he0
  have hS : ContDiff ℝ 2 (fun t : ℝ => powerSum p (v + t • h)) := by
    unfold powerSum
    apply ContDiff.sum
    intro i _hi
    have ha : ContDiff ℝ 2 (fun t : ℝ => v i + t * h i) := by fun_prop
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def] using
      (contDiff_two_abs_rpow hp).comp ha
  have hf : ContDiff ℝ 2 f := by
    apply hS.rpow_const_of_ne
    intro t
    exact (powerSum_pos (by linarith : 0 < p) (hne t)).ne'
  have hd : deriv f = fun t => normSlope p (v + t • h) h := by
    funext t
    exact (HlawkaSchatten.DiagonalConstruction.hasDerivAt_lpNorm_line
      (by linarith : 1 < p) v h t (hne t)).deriv
  have hd2 : deriv (deriv f) = fun t => normHessian p (v + t • h) h := by
    rw [hd]
    funext t
    exact (Calculus.hasDerivAt_normSlope_line hp v h t (hne t)).deriv
  have ht := taylor_one_integral hf
  rw [hd2, hd] at ht
  have hf0 : f 0 = lpNorm p v := by simp [f]
  have hf1 : f 1 = lpNorm p (v + h) := by simp [f]
  rw [hf0, hf1] at ht
  simp only [zero_smul, add_zero] at ht
  linarith only [ht]

/-- The graph Hessian in the exact Taylor formula is continuously integrable. -/
theorem continuous_graph_normHessian {p : ℝ} (hp : 2 < p)
    (v h : Fin 3 → ℝ) (hv0 : v 0 = 1) (hh0 : h 0 = 0) :
    Continuous (fun t : ℝ => normHessian p (v + t • h) h) := by
  have hS : Continuous (fun t : ℝ => powerSum p (v + t • h)) := by
    unfold powerSum
    fun_prop (disch := left; linarith)
  have hSpos (t : ℝ) : 0 < powerSum p (v + t • h) := by
    apply powerSum_pos (by linarith : 0 < p)
    intro he
    have he0 := congrFun he 0
    simpa [hv0, hh0] using he0
  have hQ : Continuous (fun t : ℝ => powerQuad p (v + t • h) h) := by
    unfold powerQuad
    fun_prop (disch := right; linarith)
  have hP : Continuous (fun t : ℝ => powerPair p (v + t • h) h) := by
    unfold powerPair
    fun_prop (disch := right; linarith)
  have he (t : ℝ) : normHessian p (v + t • h) h =
      (p - 1) * powerSum p (v + t • h) ^ (1 / p - 1) *
        (powerQuad p (v + t • h) h - powerPair p (v + t • h) h ^ 2 /
          powerSum p (v + t • h)) := by
    rw [normHessian, powerResidual_radial hp]
    intro hz
    have hz0 := congrFun hz 0
    simpa [hv0, hh0] using hz0
  simp_rw [he]
  exact (continuous_const.mul (hS.rpow_const fun t => Or.inl (hSpos t).ne')).mul
    (hQ.sub ((hP.pow 2).div hS fun t => (hSpos t).ne'))

end HlawkaSchatten.AboveExponent
