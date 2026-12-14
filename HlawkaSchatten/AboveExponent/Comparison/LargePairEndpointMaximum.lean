/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairCurvature
public import HlawkaSchatten.AboveExponent.Comparison.LargePairForwardPositive
public import HlawkaSchatten.AboveExponent.Calculus.EndpointMaximum

/-! # The actual large-pair endpoint maximum under the original guards

Every positivity, uniform-slope, regularity and curvature condition on
the complete closed interval is derived from the original Q hypotheses.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

/-- The actual unseparated endpoint function is bounded by its two endpoint values. -/
theorem largePairK1_le_max_endpoints {p r C κ V T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) :
    largePairK1 p r C κ T ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hC : 0 ≤ C := by
    rw [hCeq]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have hκ : 0 ≤ κ := by
    rw [hκeq]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hV1 : V < 1 := by linarith only [hVU]
  have hchart {x : ℝ} (hx : x ∈ Icc (3 / 10 : ℝ) V) :
      0 < largePairH p r C x ∧ 0 < largePairR p r C κ x ∧
        0 < largePairD p r κ x ∧ largePairL p r κ x ≤ 11 * (p - 2) / 20 := by
    have hdx := largePairL_uniform hp hr.le hκ hV hVU hx.1 hx.2 hdQ
    have hrx := largePairR_uniform (V := V) (T := x) (by linarith only [hp]) hr.le hC hκ hCeq
      hQ hV1 hx.1 hx.2 hguard hRQ
    have hhx := largePair_angular_forward hp hpU hr.le hrU hCeq hκeq hdQ hLU hx.1 (hx.2.trans hVU)
    exact ⟨hhx.1, hrx.2, hdx.1, hdx.2.2.trans hLU⟩
  apply Calculus.le_max_endpoints_of_critical_second_positive
    (f := largePairK1 p r C κ) (a := 3 / 10) (b := V) ?_ ?_ ⟨hT, hTV⟩
  · intro x hx
    have hh := hchart hx
    exact (contDiffAt_largePairK1 1 (r := r) (C := C) (κ := κ) hp0
      (lt_of_lt_of_le hQ hx.1) (lt_of_le_of_lt hx.2 hV1)
      hh.2.1.ne' hh.2.2.1.ne').continuousAt.continuousWithinAt
  · intro x hx hz
    have hh := hchart ⟨hx.1.le, hx.2.le⟩
    exact largePairK1_second_pos_at_critical hp hpU hr hCeq hκeq hQ.le
      (lt_trans hQ hx.1) (lt_trans hx.2 hV1) hx.1.le hguard
      hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hz

end HlawkaSchatten.AboveExponent
