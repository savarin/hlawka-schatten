/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.CoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairPowerBounds

/-! Actual powered coefficient bounds on one bracket. The positive total numerator
is derived from its product test, allowing a negative proposed lower R. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem scalarTrial_coefficient_bounds {p r b Rh Rl Tlo Th : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4)
    (hr0 : 0 ≤ r) (hrb : r ≤ b) (hb : b ≤ 33 / 250)
    (hRH : scalarTrialR p r ≤ Rh) (hRh : Rh ≤ 3 / 500)
    (hRL : Rl ≤ scalarTrialR p r)
    (hTlo : 0 ≤ Tlo) (hTL : Tlo ≤ scalarTrialT p r)
    (hTH : scalarTrialT p r ≤ Th)
    (hF : 0 < (1 - 2 * b * Rh) * (Tlo + (2 + Tlo) * Rl)) :
    (499 / 500 : ℝ) < 1 - 2 * b * Rh ∧
      1 - 2 * b * Rh ≤ scalarCPower p r ∧
      (1 - 2 * b * Rh) * (1 - Rh) / (1 + Th) ≤
        scalarTrialInputCoefficient p r * scalarUPower p r ∧
      (1 - 2 * b * Rh) * (Tlo + (2 + Tlo) * Rl) / (1 + Tlo) ≤
        scalarTrialMultiplier p r * scalarAPower p := by
  have hr15 : r ≤ 3 / 20 := by linarith only [hrb, hb]
  have hR0 : 0 ≤ scalarTrialR p r := Real.rpow_nonneg hr0 _
  have hRh0 : 0 ≤ Rh := hR0.trans hRH
  have hprod : b * Rh ≤ (33 / 250 : ℝ) * (3 / 500) :=
    mul_le_mul hb hRh hRh0 (by norm_num)
  have hc0 : (499 / 500 : ℝ) < 1 - 2 * b * Rh := by
    nlinarith only [hprod]
  have hc0pos : 0 < 1 - 2 * b * Rh := lt_trans (by norm_num) hc0
  have hc := (scalarCPower_bracket_bound hpL hpU hr0 hrb hRH).1
  have hnum : 0 ≤ Tlo + (2 + Tlo) * Rl := by
    by_contra h
    have hn : Tlo + (2 + Tlo) * Rl ≤ 0 := le_of_lt (lt_of_not_ge h)
    exact (not_le_of_gt hF) (mul_nonpos_of_nonneg_of_nonpos hc0pos.le hn)
  have hpos := scalarTrial_positive (p := p) hr0 hr15
  have hlower := stationary_coefficient_lower_bounds hpos.2.2.2.1 hpos.2.2.2.2.1
    hc0pos.le hc hTlo hTL hTH hRL hRH (show Rh ≤ 1 by linarith only [hRh]) hnum
  exact ⟨hc0, hc, hlower.1, hlower.2⟩

end HlawkaSchatten.AboveExponent.Uniform
