/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.DirectZero
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.DirectMixedEndpoints

/-! Paid endpoint prices transport to the actual skew curvature without lowering endpoint zero. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem zero_endpoint_price_to_curvature {p w X y c m : ℝ}
    (hp : 3 ≤ p) (hw : 0 ≤ w) (hmean : (p - 1) * w ≤ 1)
    (hX : 0 ≤ X) (hy : 0 < y) (hc : 0 ≤ c)
    (hprice : m ≤ c * ((p - 1 - w) * y ^ (p - 2) / p)) :
    m ≤ c * skewPowerRemainder p w X y :=
  hprice.trans (mul_le_mul_of_nonneg_left
    (skewPowerRemainder_direct_zero hp hw hmean hX hy le_rfl) hc)

theorem mixed_endpoint_prices_to_curvature {p w X y Y c m : ℝ}
    (hp : 3 ≤ p) (hw : 0 ≤ w) (hmean : w * (p - 2) < 2)
    (hX : X ∈ Icc (0 : ℝ) 1) (hY : 0 < Y) (hYy : Y ≤ y) (hc : 0 ≤ c)
    (hzero : m ≤ c * ((p - 1 - w) * y ^ (p - 2) / p))
    (hone : m ≤ c * skewPowerRemainder p w 1 Y) :
    m ≤ c * skewPowerRemainder p w X y := by
  have h := skewPowerRemainder_mixed_endpoints hp hw hmean hX hY hYy
  rcases le_total ((p - 1 - w) * y ^ (p - 2) / p) (skewPowerRemainder p w 1 Y) with hz | ho
  · rw [min_eq_left hz] at h
    exact hzero.trans (mul_le_mul_of_nonneg_left h hc)
  · rw [min_eq_right ho] at h
    exact hone.trans (mul_le_mul_of_nonneg_left h hc)

end HlawkaSchatten.AboveExponent.Uniform
