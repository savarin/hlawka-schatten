/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PhiSigns
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerIncrement
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.FixedScalars

/-! The actual scalar equation inherits both signed enclosure rules on the same root. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def scalarTrialDelta (p : ℝ) : ℝ := 2 * (3 : ℝ) ^ (1 / p) / 3

theorem scalarTrial_increment_bounds {p r : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4)
    (hr0 : 0 ≤ r) (hrU : r ≤ 33 / 250)
    (hR : scalarTrialR p r ≤ 3 / 500)
    (hdL : 43 / 50 ≤ scalarTrialDelta p) (hdU : scalarTrialDelta p ≤ 1) :
    (53 / 50 : ℝ) * r * scalarTrialR p r ≤ scalarTrialDeltaFactor p r - scalarTrialDelta p ∧
      scalarTrialDeltaFactor p r - scalarTrialDelta p ≤ (31 / 20 : ℝ) * r * scalarTrialR p r := by
  have hp1 : 1 < p := by linarith only [hpL]
  have hgamma := uniform_gamma_bounds hpL hpU
  have hR0 : 0 ≤ scalarTrialR p r := Real.rpow_nonneg hr0 _
  have h := root_power_increment hr0 hrU hR0 hR hdL hdU hgamma.1 hgamma.2
  have he : scalarTrialDeltaFactor p r - scalarTrialDelta p =
      scalarTrialDelta p * ((1 + 2 * r * scalarTrialR p r) ^ scalarTrialGamma p - 1) := by
    dsimp only [scalarTrialDeltaFactor, scalarPairBase, scalarTrialDelta, scalarTrialR]
    rw [scalar_nonnegative_power_pred hp1 hr0]
    ring
  rw [he]
  exact h

theorem scalarTrialPhi_positive {p r Tu Rh Wplus deltaLo : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4)
    (hr0 : 0 ≤ r) (hrU : r ≤ 33 / 250)
    (hR : scalarTrialR p r ≤ 3 / 500)
    (hdL : 43 / 50 ≤ scalarTrialDelta p) (hdU : scalarTrialDelta p ≤ 1)
    (hTu : scalarTrialT p r ≤ Tu) (hRh : scalarTrialR p r ≤ Rh) (hRh1 : Rh ≤ 1)
    (hW : scalarTrialW p r ≤ Wplus) (hW1 : Wplus ≤ 1)
    (hDelta : deltaLo ≤ scalarTrialDelta p)
    (hPaid : 0 < (1 - Wplus) * (1 - Rh) +
      (1 + Tu) * (deltaLo - 1 - (1 - (53 / 50 : ℝ) * r) * Rh)) :
    0 < scalarTrialPhi p r := by
  have ht0 := (scalarTrial_positive (p := p) hr0
    (show r ≤ 3 / 20 by linarith only [hrU])).1
  have hT0 : 0 ≤ scalarTrialT p r := Real.rpow_nonneg ht0.le _
  have hG := (scalarTrial_increment_bounds hpL hpU hr0 hrU hR hdL hdU).1
  have h := positiveScalarPhi_of_enclosures hrU hT0 hTu hRh hRh1 hW hW1 hDelta hG hPaid
  have he : scalarTrialDelta p + (scalarTrialDeltaFactor p r - scalarTrialDelta p) =
      scalarTrialDeltaFactor p r := by ring
  rw [he] at h
  exact h

/-- The lower proposed power may be negative; the actual power is always the same nonnegative one. -/
theorem scalarTrialPhi_negative {p r Td Rl Wminus deltaHi : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4)
    (hr0 : 0 ≤ r) (hrU : r ≤ 33 / 250)
    (hR : scalarTrialR p r ≤ 3 / 500)
    (hdL : 43 / 50 ≤ scalarTrialDelta p) (hdU : scalarTrialDelta p ≤ 1)
    (hTd : 0 ≤ Td) (hT : Td ≤ scalarTrialT p r)
    (hRl : Rl ≤ scalarTrialR p r)
    (hW : Wminus ≤ scalarTrialW p r) (hW1 : scalarTrialW p r ≤ 1)
    (hDelta : scalarTrialDelta p ≤ deltaHi)
    (hPaid : (1 - Wminus) * (1 - Rl) +
      (1 + Td) * (deltaHi - 1 - (1 - (31 / 20 : ℝ) * r) * Rl) < 0) :
    scalarTrialPhi p r < 0 := by
  have hR1 : scalarTrialR p r ≤ 1 := by linarith only [hR]
  have hG := (scalarTrial_increment_bounds hpL hpU hr0 hrU hR hdL hdU).2
  have h := negativeScalarPhi_of_enclosures hrU hTd hT hRl hR1 hW hW1 hDelta hG hPaid
  have he : scalarTrialDelta p + (scalarTrialDeltaFactor p r - scalarTrialDelta p) =
      scalarTrialDeltaFactor p r := by ring
  rw [he] at h
  exact h

end HlawkaSchatten.AboveExponent.Uniform
