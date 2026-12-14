/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairUnitGeometry

/-! # Both actual signed distance lower bounds

The dual unit row has Euclidean norm at most one. Its pairing with the
displacement gives the reverse-triangle bound without assuming its sign pattern.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Calculus

/-- The original exponent range supplies kappa^2<=2 without a numerical premise. -/
theorem largePair_kappa_sq_le_two {p : ℝ} (hp : 2 ≤ p) : ((2 : ℝ) ^ (1 / p)) ^ 2 ≤ 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hexp : (2 : ℝ) / p ≤ 1 := (div_le_one hp0).2 hp
  calc
    _ = (2 : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := Real.rpow_one _

/-- Every actual signed unit row satisfies both distance estimates required by the angular envelope. -/
theorem largePair_unit_distance {p x y v : ℝ} (hp : 2 ≤ p)
    (hunit : |x| ^ p + |y| ^ p = 1) (hv : 0 ≤ v)
    (hd : 0 < 1 - (2 : ℝ) ^ (1 / p) * v) :
    1 - 2 * v * (x + y) + 2 * v ^ 2 ≤ (x - v) ^ 2 + (y - v) ^ 2 ∧
      (1 - (2 : ℝ) ^ (1 / p) * v) ^ 2 ≤ (x - v) ^ 2 + (y - v) ^ 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hu := largePair_unit_offaxis hp hunit
  have hxE : powerGradient p x * x = |x| ^ p := by
    rw [powerGradient_mul_self hp0, powerPotential]
    field_simp [hp0.ne']
  have hyE : powerGradient p y * y = |y| ^ p := by
    rw [powerGradient_mul_self hp0, powerPotential]
    field_simp [hp0.ne']
  let J := powerGradient p x * (x - v) + powerGradient p y * (y - v)
  let Z := (x - v) ^ 2 + (y - v) ^ 2
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJ : 1 - (2 : ℝ) ^ (1 / p) * v ≤ J := by
    have hh := mul_le_mul_of_nonneg_left hu.2.1 hv
    dsimp only [J]
    nlinarith only [hh, hxE, hyE, hunit]
  have hcs : J ^ 2 ≤ ((powerGradient p x) ^ 2 + (powerGradient p y) ^ 2) * Z := by
    dsimp only [J, Z]
    nlinarith only [sq_nonneg (powerGradient p x * (y - v) - powerGradient p y * (x - v))]
  have hbound : ((powerGradient p x) ^ 2 + (powerGradient p y) ^ 2) * Z ≤ Z := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2.2.2 hZ
  have hJZ : J ^ 2 ≤ Z := hcs.trans hbound
  refine ⟨?_, ?_⟩
  · nlinarith only [hu.2.2.1]
  · exact (pow_le_pow_left₀ hd.le hJ 2).trans hJZ

end HlawkaSchatten.AboveExponent
