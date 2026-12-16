/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The same common physical coefficient pays the small and both large pair endpoints. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem pair_payment_scale {C P v z small largeQ largeV : ℝ}
    (hC : 0 < C) (hC1 : C ≤ 1) (hP : 0 < P) (hv : 0 ≤ v) (hz : 0 < z)
    (hsmall : C * small ≤ 4 * v / z) (hQ : largeQ ≤ 4 * v / z) (hV : largeV ≤ 4 * v / z) :
    small / P ≤ 4 * v / (z * C * P) ∧ max largeQ largeV / P ≤ 4 * v / (z * C * P) := by
  have hbound0 : 0 ≤ 4 * v / z := div_nonneg (by positivity) hz.le
  have hscaled : 4 * v / z ≤ (4 * v / z) / C := by
    apply (le_div_iff₀ hC).mpr
    have h := mul_le_mul_of_nonneg_left hC1 hbound0
    simpa only [mul_one] using h
  have hs : small ≤ (4 * v / z) / C :=
    (le_div_iff₀ hC).mpr (by nlinarith only [hsmall])
  have hl : max largeQ largeV ≤ (4 * v / z) / C := (max_le hQ hV).trans hscaled
  have he : ((4 * v / z) / C) / P = 4 * v / (z * C * P) := by
    field_simp [hz.ne', hC.ne', hP.ne']
    <;> ring
  exact ⟨(div_le_div_of_nonneg_right hs hP.le).trans_eq he,
    (div_le_div_of_nonneg_right hl hP.le).trans_eq he⟩

end HlawkaSchatten.AboveExponent.Uniform
