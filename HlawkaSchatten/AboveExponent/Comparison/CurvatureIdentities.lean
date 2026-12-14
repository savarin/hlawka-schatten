/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport
public import HlawkaSchatten.AboveExponent.Calculus.ChordMoments
public import Mathlib.Tactic.FieldSimp

/-!
# Exact scaling, zero endpoint and positive-chord identities

These identities include zero scale and zero first coordinate. The
moment identity at its boundary is not a derivative assertion.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set

theorem skewPowerRemainder_scale {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) (v x y : ℝ) :
    skewPowerRemainder p v (c * x) (c * y) = c ^ (p - 2) * skewPowerRemainder p v x y := by
  rw [skewPowerRemainder_integral hp, skewPowerRemainder_integral hp]
  calc
    _ = (p - 1) * ∫ t in (0 : ℝ)..1,
        c ^ (p - 2) * ((1 - (1 + v) * t) * |y + t * (x - y)| ^ (p - 2)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only
      rw [show c * y + t * (c * x - c * y) = c * (y + t * (x - y)) by ring,
        abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

theorem skewPowerRemainder_zero_left {p Y : ℝ} (hp : 2 < p) (hY : 0 ≤ Y) (v : ℝ) :
    skewPowerRemainder p v 0 Y = (p - 1 - v) * Y ^ (p - 2) / p := by
  have hpne : p ≠ 0 := ne_of_gt (by linarith)
  have hp2ne : p - 2 ≠ 0 := ne_of_gt (by linarith)
  have hf := abs_rpow_eq_linear_add_powerRemainder hp (0 : ℝ) 1
  have hr := abs_rpow_eq_linear_add_powerRemainder hp (1 : ℝ) 0
  simp only [abs_zero, abs_one, Real.zero_rpow hpne, Real.zero_rpow hp2ne,
    Real.one_rpow, zero_mul, one_mul, sub_zero, zero_sub, neg_one_sq, one_pow] at hf hr
  have hrv := congrArg (fun a : ℝ => v * a) hr
  have hunit : skewPowerRemainder p v 0 1 = (p - 1 - v) / p := by
    apply (eq_div_iff hpne).mpr
    unfold skewPowerRemainder
    nlinarith only [hf, hrv]
  calc
    skewPowerRemainder p v 0 Y = skewPowerRemainder p v (Y * 0) (Y * 1) := by
      rw [mul_zero, mul_one]
    _ = Y ^ (p - 2) * skewPowerRemainder p v 0 1 := skewPowerRemainder_scale hp hY v 0 1
    _ = _ := by rw [hunit]; ring

theorem skewPowerRemainder_positive_chord {p x y : ℝ}
    (hp : 2 < p) (hx : 0 ≤ x) (hy : 0 < y) (v : ℝ) :
    skewPowerRemainder p v x y = (p - 1) * y ^ (p - 2) *
      signedChordMoment v (p - 2) 0 (1 - x / y) := by
  have hratio : 0 ≤ x / y := div_nonneg hx hy.le
  have hunit : skewPowerRemainder p v (x / y) 1 =
      (p - 1) * signedChordMoment v (p - 2) 0 (1 - x / y) := by
    rw [skewPowerRemainder_integral hp]
    unfold signedChordMoment
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hn : 0 ≤ 1 + t * (x / y - 1) := by
      nlinarith [mul_nonneg ht.1 hratio, ht.2]
    dsimp only
    rw [abs_of_nonneg hn, show 1 + t * (x / y - 1) = 1 - t * (1 - x / y) by ring]
    simp only [pow_zero, mul_one]
  have hxdiv : y * (x / y) = x :=
    (mul_comm y (x / y)).trans (div_mul_cancel₀ x hy.ne')
  calc
    skewPowerRemainder p v x y = skewPowerRemainder p v (y * (x / y)) (y * 1) := by
      rw [hxdiv, mul_one]
    _ = y ^ (p - 2) * skewPowerRemainder p v (x / y) 1 :=
      skewPowerRemainder_scale hp hy.le v (x / y) 1
    _ = _ := by rw [hunit]; ring

end HlawkaSchatten.AboveExponent
