/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderLowerV2
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuTangentTransport
public import HlawkaSchatten.DiagonalConstruction.ScalarBounds
/-! # Original positive power tangents and weighted pair deficits -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

/-- The true tangent at x^(1/(p-1)), retaining its exact conjugate power. -/
theorem power_tangent_at_root {p x z : ℝ} (hp : 1 < p) (hx : 0 < x) (hz : 0 ≤ z) :
    p*x*z-(p-1)*x^(p/(p-1)) ≤ z^p := by
  let a : ℝ := x^(1/(p-1))
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hs : p-1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hcoef : a^(p-1)=x := by
    dsimp only [a]
    rw [←Real.rpow_mul hx.le,one_div_mul_cancel hs,Real.rpow_one]
  have hpow : a^p=x^(p/(p-1)) := by
    dsimp only [a]
    rw [←Real.rpow_mul hx.le]
    congr 1
    ring
  have hdiv : a^p/a=x := by
    calc
      a^p/a=a^p/a^(1:ℝ) := by rw [Real.rpow_one]
      _ = a^(p-1) := (Real.rpow_sub ha _ _).symm
      _ = x := hcoef
  have hpdiv : p*a^p/a=p*x := by rw [mul_div_assoc,hdiv]
  have hmul : x*a=x^(p/(p-1)) := by
    have h := (div_eq_iff ha.ne').mp hdiv
    rw [hpow] at h
    exact h.symm
  have ht := rpow_positive_tangent hp.le hz ha
  rw [hpdiv,hpow] at ht
  have hpmul := congrArg (fun v : ℝ => p*v) hmul
  nlinarith only [ht,hpmul]

/-- Each original weighted p-power term controls its true pair deficit at an arbitrary positive tangent. -/
theorem weighted_power_deficit_tangent {p x W P : ℝ}
    (hp : 1 < p) (hx : 0 < x) (hW : 0 < W) (hP : 0 ≤ P) :
    W*upperRayTangentValue p x-P^p/W^(p-1) ≤ p*x*(W-P) := by
  have h := mul_le_mul_of_nonneg_left
    (power_tangent_at_root hp hx (div_nonneg hP hW.le)) hW.le
  have hw := weighted_abs_rpow_div hW p P
  rw [abs_of_nonneg (div_nonneg hP hW.le),abs_of_nonneg hP] at hw
  rw [hw] at h
  have he : W*(p*x*(P/W)-(p-1)*x^(p/(p-1))) =
      p*x*P-(p-1)*x^(p/(p-1))*W := by field_simp [hW.ne']
  rw [he] at h
  unfold upperRayTangentValue
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
