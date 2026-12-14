/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
/-! # Original peak discount derivatives without an analytic oracle -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def peakDiscountExp (c t : ℝ) : ℝ := Real.exp (-c*(1+1/t))
noncomputable def peakDiscountBeta (c t : ℝ) : ℝ := 1-peakDiscountExp c t
noncomputable def peakDiscountLogSlope (c t : ℝ) : ℝ :=
  -c*peakDiscountExp c t/(t^2*peakDiscountBeta c t)

/-- Direct derivative of the SAME original exponential discount. -/
theorem peak_discount_exp_hasDerivAt (c t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (peakDiscountExp c) (c*peakDiscountExp c t/t^2) t := by
  have hi : HasDerivAt (fun x : ℝ => 1+1/x) (-(t^2)⁻¹) t := by
    simpa only [one_div] using (hasDerivAt_inv ht).const_add 1
  have h := (hi.const_mul (-c)).exp
  convert! h using 1 <;> simp only [peakDiscountExp] <;> field_simp <;> ring

/-- Exact beta derivative, retaining the .68-derived parameter for the later caller. -/
theorem peak_discount_beta_hasDerivAt (c t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (peakDiscountBeta c) (-c*peakDiscountExp c t/t^2) t := by
  have h := (hasDerivAt_const t (1:ℝ)).sub (peak_discount_exp_hasDerivAt c t ht)
  convert! h using 1 <;> ring

/-- The logarithmic slope is the derivative of the actual log beta, when beta is nonzero. -/
theorem peak_discount_log_hasDerivAt (c t : ℝ) (ht : t ≠ 0)
    (hbeta : peakDiscountBeta c t ≠ 0) :
    HasDerivAt (fun x => Real.log (peakDiscountBeta c x)) (peakDiscountLogSlope c t) t := by
  have h := (peak_discount_beta_hasDerivAt c t ht).log hbeta
  convert! h using 1 <;> dsimp only [peakDiscountLogSlope] <;> field_simp <;> ring

/-- Exact log-curvature identity; zero beta is explicitly excluded, never divided away. -/
theorem peak_discount_logSlope_hasDerivAt (c t : ℝ) (ht : t ≠ 0)
    (hbeta : peakDiscountBeta c t ≠ 0) :
    HasDerivAt (peakDiscountLogSlope c)
      (c*peakDiscountExp c t*(2*t*peakDiscountBeta c t-c)/(t^4*peakDiscountBeta c t^2)) t := by
  have hnum := (peak_discount_exp_hasDerivAt c t ht).const_mul (-c)
  have hden := ((hasDerivAt_id t).pow 2).mul (peak_discount_beta_hasDerivAt c t ht)
  have h := hnum.div hden (mul_ne_zero (pow_ne_zero 2 ht) hbeta)
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq] at h
  convert! h using 1 <;> (try dsimp only [peakDiscountLogSlope]) <;>
    field_simp [ht,hbeta] <;> (try dsimp only [peakDiscountBeta]) <;> ring

end HlawkaSchatten.AboveExponent
