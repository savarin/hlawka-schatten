/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.ShortChord
public import HlawkaSchatten.AboveExponent.Comparison.DirectCurvature

/-! Actual skew-curvature endpoints; all physical and finite payment premises remain explicit. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

noncomputable def shortEndpointFactor (p w Y : ℝ) : ℝ :=
  (p - 1) * ((1 - w) * ((1 + Y) / 2) / 2 -
    (201 / 200 : ℝ) * (1 + w) * (p - 2) * (1 - Y) / 12)

theorem skewPowerRemainder_endpoint_one_lower {p w Y : ℝ}
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hY : 59 / 100 ≤ Y) (hY1 : Y ≤ 1) :
    ((1 + Y) / 2) ^ (p - 3) * shortEndpointFactor p w Y ≤
      skewPowerRemainder p w 1 Y := by
  have h := shortChord_integral_lower hp3 hp4 hw0 hw1 hY hY1
  have heq : skewPowerRemainder p w 1 Y =
      (p - 1) * (∫ q in (0 : ℝ)..1,
        (1 - (1 + w) * q) * (Y + (1 - Y) * q) ^ (p - 2)) := by
    rw [skewPowerRemainder_integral (by linarith : 2 < p)]
    congr 1
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hq
    have hpos : 0 ≤ Y + q * (1 - Y) := by
      have hY0 : 0 ≤ Y := by linarith
      exact add_nonneg hY0 (mul_nonneg hq.1 (sub_nonneg.mpr hY1))
    change (1 - (1 + w) * q) * |Y + q * (1 - Y)| ^ (p - 2) =
      (1 - (1 + w) * q) * (Y + (1 - Y) * q) ^ (p - 2)
    rw [abs_of_nonneg hpos]
    congr 2
    ring
  rw [heq]
  dsimp only [shortEndpointFactor]
  convert h using 1 <;> ring

/-- The actual short-row minimum retains both endpoints until both have been paid. -/
theorem skewPowerRemainder_uniform_endpoints {p w x y Y : ℝ}
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hmean : w * (p - 2) < 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hY : 59 / 100 ≤ Y) (hYy : Y ≤ y) (hy1 : y ≤ 1) :
    min ((p - 1 - w) * Y ^ (p - 2) / p)
      (((1 + Y) / 2) ^ (p - 3) * shortEndpointFactor p w Y) ≤
      skewPowerRemainder p w x y := by
  have hY0 : 0 < Y := by linarith
  exact (min_le_min le_rfl (skewPowerRemainder_endpoint_one_lower hp3 hp4 hw0 hw1.le
    hY (hYy.trans hy1))).trans
    (skewPowerRemainder_direct hp3 hw0 hw1 hmean hx0 hx1 hY0 hYy hy1)

/-- A cleared polynomial comparison pays endpoint one only after the sign of its factor is paid. -/
theorem shortEndpoint_paid {p w Y c : ℝ}
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hY : 59 / 100 ≤ Y) (hY1 : Y ≤ 1)
    (hFactor : 0 ≤ shortEndpointFactor p w Y)
    (hPaid : c ≤ (1 - (p - 3) * (1 - (1 + Y) / 2) / ((1 + Y) / 2)) *
      shortEndpointFactor p w Y) :
    c ≤ skewPowerRemainder p w 1 Y := by
  have hpower := (shortChord_power_lower (show 0 ≤ p - 3 by linarith)
    (show p - 3 ≤ 5 / 4 by linarith) hY).2
  exact (hPaid.trans (mul_le_mul_of_nonneg_right hpower hFactor)).trans
    (skewPowerRemainder_endpoint_one_lower hp3 hp4 hw0 hw1 hY hY1)

end HlawkaSchatten.AboveExponent.Uniform
