/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Positive denominator bounds retain the shared numerator.
The parameter-power bound uses its lower endpoint. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem positive_ratio_enclosure {W Wlo Wh Y Ylo Yh : ℝ}
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ W) (hWh : W ≤ Wh)
    (hYlo0 : 0 < Ylo) (hYlo : Ylo ≤ Y) (hYh : Y ≤ Yh) :
    Wlo / Yh ≤ W / Y ∧ W / Y ≤ Wh / Ylo := by
  have hY0 : 0 < Y := hYlo0.trans_le hYlo
  have hYh0 : 0 < Yh := hY0.trans_le hYh
  have hW0 : 0 ≤ W := hWlo0.trans hWlo
  have hWh0 : 0 ≤ Wh := hW0.trans hWh
  constructor
  · exact (div_le_div_of_nonneg_right hWlo hYh0.le).trans
      (div_le_div_of_nonneg_left hW0 hY0 hYh)
  · exact (div_le_div_of_nonneg_right hWh hY0.le).trans
      (div_le_div_of_nonneg_left hWh0 hYlo0 hYlo)

theorem parameter_beta_lower {p t tlo Tlo : ℝ}
    (hp : 2 ≤ p) (htlo0 : 0 < tlo) (ht : tlo ≤ t)
    (hTlo : Tlo ≤ tlo ^ (p - 1)) : Tlo / tlo ≤ t ^ (p - 2) := by
  calc
    Tlo / tlo ≤ tlo ^ (p - 1) / tlo := div_le_div_of_nonneg_right hTlo htlo0.le
    _ = tlo ^ (p - 2) := by
      rw [← Real.rpow_sub_one htlo0.ne']
      congr 1
      ring
    _ ≤ t ^ (p - 2) := Real.rpow_le_rpow htlo0.le ht (by linarith only [hp])

theorem positive_product_ratio_enclosure {v h hlo hhi W Wlo Wh Y Ylo Yh : ℝ}
    (hv : 0 ≤ v) (hhlo0 : 0 ≤ hlo) (hhlo : hlo ≤ h) (hhhi : h ≤ hhi)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ W) (hWh : W ≤ Wh)
    (hYlo0 : 0 < Ylo) (hYlo : Ylo ≤ Y) (hYh : Y ≤ Yh) :
    v * hlo * Wlo / Yh ≤ v * h * W / Y ∧ v * h * W / Y ≤ v * hhi * Wh / Ylo := by
  have hq := positive_ratio_enclosure hWlo0 hWlo hWh hYlo0 hYlo hYh
  have hY0 : 0 < Y := hYlo0.trans_le hYlo
  have hW0 : 0 ≤ W := hWlo0.trans hWlo
  have hh0 : 0 ≤ h := hhlo0.trans hhlo
  have hq0 : 0 ≤ W / Y := div_nonneg hW0 hY0.le
  have hl := mul_le_mul hhlo hq.1 (div_nonneg hWlo0 (hY0.trans_le hYh).le) hh0
  have hu := mul_le_mul hhhi hq.2 hq0 (hh0.trans hhhi)
  constructor
  · convert mul_le_mul_of_nonneg_left hl hv using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hu hv using 1 <;> ring

end HlawkaSchatten.AboveExponent.Uniform
