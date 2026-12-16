/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.FixedScalars
public import HlawkaSchatten.AboveExponent.Uniform.Trial.Continuity
public import HlawkaSchatten.AboveExponent.Foundation.CyclicBridge
public import HlawkaSchatten.AboveExponent.Calculus.EntropyDriftBounds

/-! The actual critical exponent pays both row coverage and the strict left endpoint sign. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

theorem uniform_actual_exponent_lower {p : ℝ} (hp : criticalExponent < p) :
    (5419 / 2000 : ℝ) < p ∧ (27 / 10 : ℝ) < p := by
  have hlo := criticalExponent_mem_drift_interval.1.trans hp
  exact ⟨hlo, by linarith only [hlo]⟩

theorem uniform_actual_delta_bounds {p : ℝ} (hp : criticalExponent < p) (hpU : p ≤ 17 / 4) :
    2 * (3 : ℝ) ^ (1 / p) / 3 ∈ Ioo (43 / 50 : ℝ) 1 := by
  have hp0 : 0 < p := by linarith [(uniform_actual_exponent_lower hp).2]
  exact ⟨uniform_delta_lower hp0 hpU, by linarith only [rpow_three_lt_three_halves hp]⟩

theorem uniform_actual_gamma_bounds {p : ℝ} (hp : criticalExponent < p) (hpU : p ≤ 17 / 4) :
    scalarTrialGamma p ∈ Icc (17 / 27 : ℝ) (13 / 17) :=
  uniform_gamma_bounds (uniform_actual_exponent_lower hp).2.le hpU

theorem uniform_actual_phi_zero_negative {p : ℝ} (hp : criticalExponent < p) :
    scalarTrialPhi p 0 < 0 := by
  have hp1 : 1 < p := by linarith [(uniform_actual_exponent_lower hp).2]
  rw [scalarTrialPhi_zero hp1]
  linarith only [rpow_three_lt_three_halves hp]

theorem uniform_actual_lower_row {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    (p - 5419 / 2000) / (581 / 2000) ∈ Icc (0 : ℝ) 1 ∧
      p = 5419 / 2000 + (581 / 2000) * ((p - 5419 / 2000) / (581 / 2000)) :=
  uniform_lower_affine (uniform_actual_exponent_lower hp).1.le hp3

end HlawkaSchatten.AboveExponent.Uniform
