/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.BracketedTrial
public import HlawkaSchatten.AboveExponent.Uniform.Trial.CostBindings

/-! Construct the trial packet from its selected bracketed root, without a second choice. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

/-- Actual row producers must supply their literal `lower` and `upper` functions and their IVT root. -/
noncomputable def bracketedTrialOfRoot {p lower upper r : ℝ}
    (hp : 27 / 10 ≤ p) (hLower : max 0 lower < r) (hUpper : r < upper)
    (hCap : upper < 33 / 250) (hPhi : scalarTrialPhi p r = 0) :
    BracketedTrial p lower upper := by
  have hr : 0 < r := (le_max_left 0 lower).trans_lt hLower
  have hr15 : r ≤ 3 / 20 := by linarith only [hUpper, hCap]
  have hw := scalarTrial_weights hp hr hr15 hPhi
  have hj := scalarTrial_jet hp hr hr15 hPhi
  exact {
    root := r
    multiplier := scalarTrialMultiplier p r
    lower_root := hLower
    root_upper := hUpper
    upper_cap := hCap
    multiplier_pos := hw.2.1.1
    multiplier_lt_one := hw.2.1.2
    cost_zero := hj.1
    slope_zero := hj.2 }

theorem bracketedTrialOfRoot_root {p lower upper r : ℝ}
    (hp : 27 / 10 ≤ p) (hLower : max 0 lower < r) (hUpper : r < upper)
    (hCap : upper < 33 / 250) (hPhi : scalarTrialPhi p r = 0) :
    (bracketedTrialOfRoot hp hLower hUpper hCap hPhi).root = r := rfl

theorem bracketedTrialOfRoot_multiplier {p lower upper r : ℝ}
    (hp : 27 / 10 ≤ p) (hLower : max 0 lower < r) (hUpper : r < upper)
    (hCap : upper < 33 / 250) (hPhi : scalarTrialPhi p r = 0) :
    (bracketedTrialOfRoot hp hLower hUpper hCap hPhi).multiplier = scalarTrialMultiplier p r := rfl

end HlawkaSchatten.AboveExponent.Uniform
