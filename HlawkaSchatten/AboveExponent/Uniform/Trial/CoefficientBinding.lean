/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.BracketedTrial
public import HlawkaSchatten.AboveExponent.Uniform.Trial.CostBindings

/-! Recover the literal scalar coefficients from the SAME trial's cost and slope.
This does not select a second root or identify a global optimizer. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

namespace BracketedTrial

theorem scalar_coefficient_binding {p lower upper : ℝ} (d : BracketedTrial p lower upper)
    (hp : 2 < p) :
    scalarTrialInputCoefficient p d.root = 2 - d.multiplier ∧
      scalarTrialMultiplier p d.root = d.multiplier := by
  have hp1 : 1 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hr0 := d.root_pos.le
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := p) hr0 hr15
  have ha := hpos.2.2.2.1
  have hu := hpos.2.2.2.2.1
  have hT : 0 < 1 + scalarTrialT p d.root := by
    have h := Real.rpow_pos_of_pos hpos.1 (p - 1)
    change 0 < scalarTrialT p d.root at h
    linarith only [h]
  have hcost := d.cost_zero
  have hslope := d.slope_zero
  change cyclicCostPerInput p d.multiplier (scalarTrialParameter d.root) = 0 at hcost
  change cyclicCostSlope p d.multiplier (scalarTrialParameter d.root) = 0 at hslope
  rw [scalarCyclic_cost_binding hp0 hr0 hr15,
    (scalarRoot_euler_bindings hp1 hr0 hr15).1,
    (scalarRoot_euler_bindings hp1 hr0 hr15).2] at hcost
  rw [scalarCyclic_slope_binding hp hr0 hr15] at hslope
  have hoff : (2 - d.multiplier) * scalarUPower p d.root +
      d.multiplier * scalarAPower p -
      (1 + scalarTrialR p d.root) * scalarCPower p d.root = 0 := by
    dsimp only [scalarTrialParameter] at hcost
    linear_combination (1 / 2 : ℝ) * hcost - ((1 - 2 * d.root) / 2) * hslope
  constructor
  · unfold scalarTrialInputCoefficient stationaryInputCoefficient
    apply (div_eq_iff (mul_ne_zero hT.ne' hu.ne')).mpr
    linear_combination -hoff - hslope
  · unfold scalarTrialMultiplier stationaryTotalCoefficient
    apply (div_eq_iff (mul_ne_zero hT.ne' ha.ne')).mpr
    linear_combination hslope - scalarTrialT p d.root * hoff

end BracketedTrial
end HlawkaSchatten.AboveExponent.Uniform
