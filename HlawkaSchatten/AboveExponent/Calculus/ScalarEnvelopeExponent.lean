/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.DiagonalConstruction.ScalarBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exponent transport for the original two-point envelope

Weighted Jensen gives its full exponent direction. The elementary
cubic reserve below avoids a derivative or endpoint secant assumption.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction

/-- The same two-point power mean increases with the exponent, including its zero coordinate. -/
theorem scalarEnvelopeRoot_mono_exponent {p u x : ℝ} (hp : 0 < p) (hpu : p ≤ u) (hx : 0 ≤ x) :
    scalarEnvelopeRoot p x ≤ scalarEnvelopeRoot u x := by
  let A := (1 + x ^ p) / 2
  let B := (1 + x ^ u) / 2
  have hu : 0 < u := hp.trans_le hpu
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hq : 1 ≤ u / p := (one_le_div hp).mpr hpu
  have hj := (convexOn_rpow hq).2 zero_le_one (Real.rpow_nonneg hx p)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hj
  rw [← Real.rpow_mul hx] at hj
  have he : p * (u / p) = u := by field_simp [hp.ne']
  rw [he] at hj
  have hmeanA : (1 / 2 : ℝ) * 1 + (1 / 2) * x ^ p = A := by dsimp only [A]; ring
  have hmeanB : (1 / 2 : ℝ) * 1 + (1 / 2) * x ^ u = B := by dsimp only [B]; ring
  rw [hmeanA, hmeanB] at hj
  have hj' : A ^ (u / p) ≤ B := hj
  have hpowers : scalarEnvelopeRoot p x ^ u ≤ scalarEnvelopeRoot u x ^ u := by
    unfold scalarEnvelopeRoot
    rw [← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le,
      one_div_mul_cancel hu.ne', Real.rpow_one]
    convert! hj' using 1 <;> ring
  exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _) hu).mp hpowers

/-- The actual cubic envelope is strictly below the half-reciprocal cost for every1<S<=3. -/
theorem cubic_envelope_half_contradiction {S P : ℝ} (hS : 1 < S) (hS3 : S ≤ 3)
    (hP : (3 * S + 1) / 2 ≤ P) (hcube : P ^ 3 ≤ 4 * (S ^ 3 + 1)) : False := by
  have hS0 : 0 ≤ S := (zero_lt_one.trans hS).le
  have hSq := mul_nonneg hS0 (sub_nonneg.mpr hS3)
  have hreserve : 0 < -5 * S ^ 2 + 22 * S + 31 := by nlinarith only [hSq, hS]
  have hprod := mul_pos (sub_pos.mpr hS) hreserve
  have hbase : 0 ≤ (3 * S + 1) / 2 := by positivity
  have hpow := pow_le_pow_left₀ hbase hP 3
  nlinarith only [hprod, hpow, hcube]

end HlawkaSchatten.AboveExponent
