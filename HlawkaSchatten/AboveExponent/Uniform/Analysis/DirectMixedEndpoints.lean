/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.CurvatureIdentities
import all HlawkaSchatten.AboveExponent.Comparison.DirectCurvature
import Batteries.Tactic.OpenPrivate

/-! The zero endpoint uses the actual second coordinate; only endpoint one is lowered. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set
open private direct_first_endpoint_min direct_second_monotone from
  HlawkaSchatten.AboveExponent.Comparison.DirectCurvature

/-- No first-endpoint payment is weakened by replacing the actual second coordinate by Y. -/
theorem skewPowerRemainder_mixed_endpoints {p v x y Y : ℝ}
    (hp : 3 ≤ p) (hv : 0 ≤ v) (hmean : v * (p - 2) < 2)
    (hx : x ∈ Icc (0 : ℝ) 1) (hY : 0 < Y) (hYy : Y ≤ y) :
    min ((p - 1 - v) * y ^ (p - 2) / p) (skewPowerRemainder p v 1 Y) ≤
      skewPowerRemainder p v x y := by
  have hy : 0 < y := hY.trans_le hYy
  have ho := direct_second_monotone hp hv hmean hY hy hYy
  calc
    _ = min (skewPowerRemainder p v 0 y) (skewPowerRemainder p v 1 Y) := by
      rw [skewPowerRemainder_zero_left (by linarith : 2 < p) hy.le]
    _ ≤ min (skewPowerRemainder p v 0 y) (skewPowerRemainder p v 1 y) :=
      min_le_min le_rfl ho
    _ ≤ _ := direct_first_endpoint_min hp hx hy hv

end HlawkaSchatten.AboveExponent.Uniform
