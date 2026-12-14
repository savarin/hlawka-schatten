/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.AngularParameterChange
public import Mathlib.Tactic.LinearCombination

/-!
# Original projected endpoint angular budgets

Only the original angular relation is transported. In particular these
endpoint data acquire no unit-row constraints or new stationarity.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def tEndpointPower (r G : ℝ) : ℝ := G + (1 - G) * r

/-- The original endpoint entries lie between the endpoint power and one. -/
theorem tEndpointPower_mem {r G : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) : tEndpointPower r G ∈ Set.Icc r 1 := by
  constructor
  · have hh := mul_nonneg hG.1 (sub_nonneg.mpr hr.2)
    dsimp only [tEndpointPower]
    nlinarith only [hh]
  · have hh := mul_nonneg (sub_nonneg.mpr hG.2) (sub_nonneg.mpr hr.2)
    dsimp only [tEndpointPower]
    nlinarith only [hh]

/-- Every original projected endpoint has its exact unprimed angular budget. -/
theorem tEndpointPower_budget {ell G0 G1 G2 r : ℝ}
    (hbudget : ell * G0 + (2 - ell) * (G1 + G2) = 2) :
    ell * tEndpointPower r G0 +
      (2 - ell) * (tEndpointPower r G1 + tEndpointPower r G2) = 2 + (2 - ell) * r := by
  unfold tEndpointPower
  linear_combination (1 - r) * hbudget

/-- The original T endpoint has nonpositive primed excess for every nonnegative multiplier. -/
theorem tEndpointPower_primed_nonpos {ell ell' G0 G1 G2 r D : ℝ}
    (hell : ell < 2) (hprime : ell ≤ ell') (hD : 0 ≤ D)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hG0 : G0 ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : ell * G0 + (2 - ell) * (G1 + G2) = 2) :
    D * (ell' * tEndpointPower r G0 +
      (2 - ell') * (tEndpointPower r G1 + tEndpointPower r G2) -
        (2 + (2 - ell') * r)) ≤ 0 :=
  angular_parameter_excess_nonpos hell hprime (tEndpointPower_mem hr hG0).2 hD
    (tEndpointPower_budget hbudget)

end HlawkaSchatten.AboveExponent
