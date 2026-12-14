/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.PlaneRepresentation
public import HlawkaSchatten.AboveExponent.Foundation.Defs
public import HlawkaSchatten.ScalarHlawka

/-!
# Hlawka in two coordinates

The explicit norm representation transfers the scalar inequality by
integration against its nonnegative density. Signed and zero inputs remain included.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory

private noncomputable def planeLinear (t : ℝ) (v : Fin 2 → ℝ) : ℝ := v 0 - t * v 1

private theorem planeLinear_add (t : ℝ) (v w : Fin 2 → ℝ) :
    planeLinear t (v + w) = planeLinear t v + planeLinear t w := by
  simp only [planeLinear, Pi.add_apply]
  ring

private noncomputable def planeKernelEval (p : ℝ) (v : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  |planeLinear t v| * planeDensity p t

private theorem density_nonneg {p : ℝ} (hp : 2 < p) (t : ℝ) : 0 ≤ planeDensity p t := by
  unfold planeDensity
  have h : 0 ≤ (p - 1) / 2 := by linarith
  exact mul_nonneg (mul_nonneg h (Real.rpow_nonneg (abs_nonneg t) _))
    (Real.rpow_nonneg (by positivity) _)

private theorem kernel_integrable {p : ℝ} (hp : 2 < p) (v : Fin 2 → ℝ) :
    Integrable (planeKernelEval p v) := by
  exact integrable_planeDensity_abs hp (v 0) (v 1)

private theorem kernel_integral {p : ℝ} (hp : 2 < p) (v : Fin 2 → ℝ) :
    (∫ t : ℝ, planeKernelEval p v t) = lpNorm p v := by
  have hv : (![v 0, v 1] : Fin 2 → ℝ) = v := by
    ext i
    fin_cases i <;> rfl
  have h := lpNorm_finTwo_eq_integral hp (v 0) (v 1)
  rw [hv] at h
  exact h.symm

theorem hlawka_finTwo {p : ℝ} (hp : 2 < p) (a b c : Fin 2 → ℝ) :
    pairSizeSum (lpNorm p) a b c ≤
      inputSizeSum (lpNorm p) a b c + lpNorm p (a + b + c) := by
  have hi (v : Fin 2 → ℝ) := kernel_integrable hp v
  have i₂ (v w : Fin 2 → ℝ) : Integrable (fun t =>
      planeKernelEval p v t + planeKernelEval p w t) := (hi v).add (hi w)
  have i₃ (v w u : Fin 2 → ℝ) : Integrable (fun t =>
      planeKernelEval p v t + planeKernelEval p w t + planeKernelEval p u t) :=
    (i₂ v w).add (hi u)
  have hwise (t : ℝ) :
      planeKernelEval p (a + b) t + planeKernelEval p (a + c) t +
          planeKernelEval p (b + c) t ≤
        planeKernelEval p a t + planeKernelEval p b t + planeKernelEval p c t +
          planeKernelEval p (a + b + c) t := by
    have h := mul_le_mul_of_nonneg_right
      (abs_pair_sums_le (planeLinear t a) (planeLinear t b) (planeLinear t c))
      (density_nonneg hp t)
    simpa only [planeKernelEval, planeLinear_add, add_mul] using h
  have hInt := integral_mono (((hi (a + b)).add (hi (a + c))).add (hi (b + c)))
    ((((hi a).add (hi b)).add (hi c)).add (hi (a + b + c))) hwise
  change (∫ t : ℝ, planeKernelEval p (a + b) t + planeKernelEval p (a + c) t +
      planeKernelEval p (b + c) t) ≤
    (∫ t : ℝ, planeKernelEval p a t + planeKernelEval p b t + planeKernelEval p c t +
      planeKernelEval p (a + b + c) t) at hInt
  rw [integral_add (i₂ (a + b) (a + c)) (hi (b + c)),
    integral_add (hi (a + b)) (hi (a + c)),
    integral_add (i₃ a b c) (hi (a + b + c)),
    integral_add (i₂ a b) (hi c), integral_add (hi a) (hi b)] at hInt
  simpa only [kernel_integral hp, pairSizeSum, inputSizeSum] using hInt

end HlawkaSchatten.AboveExponent
