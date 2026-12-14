/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Exact two-knot covariance and common angular payment -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The exact covariance identity retains both original knot values. -/
theorem two_knot_covariance {a b x0 x1 y0 y1 : ℝ} (hab : a+b=1) :
    a*x0*y0+b*x1*y1-(a*x0+b*x1)*(a*y0+b*y1) = a*b*(x0-x1)*(y0-y1) := by
  rw [show b=1-a by linarith only [hab]]
  ring

/-- Equal ordering of the two factors pays the original product-of-means comparison. -/
theorem two_knot_product_lower {a b x0 x1 y0 y1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (horder : 0 ≤ (x0-x1)*(y0-y1)) :
    (a*x0+b*x1)*(a*y0+b*y1) ≤ a*x0*y0+b*x1*y1 := by
  have he := two_knot_covariance (x0:=x0) (x1:=x1) (y0:=y0) (y1:=y1) hab
  have hh := mul_nonneg (mul_nonneg ha hb) horder
  nlinarith only [he, hh]

/-- The original COMMON DDD multiplier pays its angular interpolation without a cap. -/
theorem two_knot_common_angular_nonneg {a b M0 M1 L0 L1 ell : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (horder : 0 ≤ (M0-M1)*(L0-L1)) (hell : ell ≤ a*L0+b*L1) :
    0 ≤ a*M0*(L0-ell)+b*M1*(L1-ell) := by
  have hc := two_knot_product_lower ha hb hab horder
  have hM : 0 ≤ a*M0+b*M1 := add_nonneg (mul_nonneg ha hM0) (mul_nonneg hb hM1)
  have hp := mul_nonneg hM (sub_nonneg.mpr hell)
  nlinarith only [hc, hp]

/-- Original affine multiplier M=t*d+c is ordered with its reciprocal-exponent knots. -/
theorem two_knot_affine_multiplier_order {t0 t1 d c L0 L1 : ℝ}
    (hd : 0 ≤ d) (ht : t0 ≤ t1) (hL : L0 ≤ L1) :
    0 ≤ ((t0*d+c)-(t1*d+c))*(L0-L1) := by
  have hM : t0*d+c ≤ t1*d+c := add_le_add (mul_le_mul_of_nonneg_right ht hd) le_rfl
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hM) (sub_nonpos.mpr hL)

/-- SAME input-size sum and original upper curve pay the entire interpolated target. -/
theorem two_knot_target_upper {a b L0 L1 ell S E : ℝ}
    (hab : a+b=1) (hS : 1 ≤ S) (hell : ell ≤ a*L0+b*L1) :
    a*((2-L0)*S+L0+E)+b*((2-L1)*S+L1+E) ≤ (2-ell)*S+ell+E := by
  have he : a*((2-L0)*S+L0+E)+b*((2-L1)*S+L1+E) =
      (2-ell)*S+ell+E - (a*L0+b*L1-ell)*(S-1) := by
    rw [show b=1-a by linarith only [hab]]
    ring
  rw [he]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hell) (sub_nonneg.mpr hS))

end HlawkaSchatten.AboveExponent
