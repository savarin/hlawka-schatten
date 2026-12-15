/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.ExponentialFraction
public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialLogBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Decrease of the excess in the first fixed-trial factor

The derivative and its sign are derived from the actual logarithmic
parameters at every real exponent on the closed upper ray.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
open HlawkaSchatten.AboveExponent.Calculus Set

noncomputable def extra (p : ℝ) : ℝ :=
  (1 - Real.exp (-z p)) / (Real.exp (u p) - 1)

theorem extra_hasDerivAt_neg {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ r : ℝ, HasDerivAt extra r p ∧ r < 0 := by
  have hp0 : 0 < p := by linarith only [hp]
  let fp := (73 / 100 : ℝ) ^ p * Real.log (73 / 100 : ℝ) / (2 + (73 / 100 : ℝ) ^ p)
  let dz := (fp * p - increment p) / p ^ 2
  let du := -(u p) / p
  have hU : HasDerivAt u du p := by
    have h := (hasDerivAt_const p (Real.log (2 : ℝ))).div (hasDerivAt_id p) hp0.ne'
    convert! h using 1 <;> simp only [u, du, Pi.div_apply, id_eq, zero_mul, mul_one] <;>
      field_simp [hp0.ne'] <;> ring
  have hZ : HasDerivAt z dz p := by
    have h := (increment_hasDerivAt p).div (hasDerivAt_id p) hp0.ne'
    convert! h using 1 <;> simp only [z, dz, fp, Pi.div_apply, id_eq, mul_one] <;> ring
  have hpdu : p * du = -(u p) := by
    dsimp only [du]
    field_simp [hp0.ne'] <;> ring
  have hpdz : p * dz ≤ -2 * z p := by
    have hr := increment_rate hp
    change p * fp ≤ -increment p at hr
    have he : p * dz = (p * fp - increment p) / p := by
      dsimp only [dz]
      field_simp [hp0.ne'] <;> ring
    rw [he]
    have h := div_le_div_of_nonneg_right
      (show p * fp - increment p ≤ -2 * increment p by linarith only [hr]) hp0.le
    simpa only [z, mul_div_assoc] using h
  obtain ⟨hu, hz, hs⟩ := parameters_small hp
  have hr := exponential_fraction_hasDerivAt hU hZ hu
  change HasDerivAt extra _ p at hr
  exact ⟨_, hr, exponential_fraction_slope_neg hp0 hu hz hs hpdu hpdz⟩

theorem extra_antitone : AntitoneOn extra (Ici (17 / 4 : ℝ)) := by
  have hc : ContinuousOn extra (Ici (17 / 4 : ℝ)) := by
    intro p hp
    obtain ⟨r, hr, _hneg⟩ := extra_hasDerivAt_neg hp
    exact hr.continuousAt.continuousWithinAt
  apply (strictAntiOn_of_deriv_neg (convex_Ici (17 / 4 : ℝ)) hc ?_).antitoneOn
  intro p hp
  obtain ⟨r, hr, hneg⟩ := extra_hasDerivAt_neg (show (17 / 4 : ℝ) ≤ p from interior_subset hp)
  rw [hr.deriv]
  exact hneg

theorem extra_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) : 0 < extra p := by
  obtain ⟨hu, hz, _hs⟩ := parameters_small hp
  apply div_pos
  · apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr
      (show -z p < 0 by linarith only [hz])
  · apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hu

end HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
