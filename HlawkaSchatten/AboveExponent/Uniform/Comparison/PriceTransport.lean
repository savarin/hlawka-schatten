/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Cleared coefficient prices transport to the actual powered coordinate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem price_of_factor_bounds {P B g J k n b m : ℝ}
    (hP : 0 ≤ P) (hb : 0 ≤ b) (hJ : 0 < J) (hk : 0 ≤ k) (hn : 0 < n)
    (hcoeff : g / J ≤ P) (hpower : b ≤ B) (hpaid : m * n * J < g * k * b) :
    m ≤ P * k * B / n := by
  have hbase : m < (g * k * b) / (n * J) :=
    (lt_div_iff₀ (mul_pos hn hJ)).mpr (by nlinarith only [hpaid])
  have he : (g * k * b) / (n * J) = (g / J) * k * b / n := by
    field_simp [hJ.ne', hn.ne']
    <;> ring
  rw [he] at hbase
  have hprod := mul_le_mul hcoeff hpower hb hP
  have hscale := mul_le_mul_of_nonneg_left hprod hk
  have hdiv := div_le_div_of_nonneg_right hscale hn.le
  have hdiv' : (g / J) * k * b / n ≤ P * k * B / n := by
    convert hdiv using 1 <;> ring
  exact hbase.le.trans hdiv'

theorem input_curvature_scale {p A u t k n : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    u * ((A * k / n) * (t * u) ^ (p - 2)) =
      (A * u ^ (p - 1)) * k * t ^ (p - 2) / n := by
  rw [Real.mul_rpow ht hu.le, show p - 1 = (p - 2) + 1 by ring,
    Real.rpow_add_one hu.ne']
  ring

theorem input_coordinate_price {p A u t k n g J b m : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hJ : 0 < J) (hk : 0 ≤ k) (hn : 0 < n)
    (hcoeff : g / J ≤ A * u ^ (p - 1)) (hpower : b ≤ t ^ (p - 2))
    (hpaid : m * n * J < g * k * b) :
    m / u ≤ (A * k / n) * (t * u) ^ (p - 2) := by
  have h := price_of_factor_bounds (mul_nonneg hA (Real.rpow_nonneg hu.le _)) hb hJ hk hn
    hcoeff hpower hpaid
  apply (div_le_iff₀ hu).mpr
  rw [mul_comm _ u, input_curvature_scale hu ht]
  exact h

end HlawkaSchatten.AboveExponent.Uniform
