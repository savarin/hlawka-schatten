/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.WeightOrder
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Actual positive scalar powers and the common root equation,
with no selected minimizer premise. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

noncomputable def scalarTrialParameter (r : ℝ) : ℝ := 1 - 2 * r
noncomputable def scalarTrialGamma (p : ℝ) : ℝ := (p - 1) / p
noncomputable def scalarTrialT (p r : ℝ) : ℝ := (scalarTrialParameter r) ^ (p - 1)
noncomputable def scalarTrialR (p r : ℝ) : ℝ := r ^ (p - 1)
noncomputable def scalarInputBase (p r : ℝ) : ℝ := 2 + (scalarTrialParameter r) ^ p
noncomputable def scalarPairBase (p r : ℝ) : ℝ := 1 + 2 * r ^ p
noncomputable def scalarAPower (p : ℝ) : ℝ := (3 : ℝ) ^ (-scalarTrialGamma p)
noncomputable def scalarUPower (p r : ℝ) : ℝ := scalarInputBase p r ^ (-scalarTrialGamma p)
noncomputable def scalarCPower (p r : ℝ) : ℝ := scalarPairBase p r ^ (-scalarTrialGamma p)
noncomputable def scalarTrialW (p r : ℝ) : ℝ := (scalarInputBase p r / 3) ^ scalarTrialGamma p
noncomputable def scalarTrialDeltaFactor (p r : ℝ) : ℝ :=
  (2 * (3 : ℝ) ^ (1 / p) / 3) * scalarPairBase p r ^ scalarTrialGamma p
noncomputable def scalarTrialPhi (p r : ℝ) : ℝ :=
  stationaryScalarPhi (scalarTrialT p r) (scalarTrialR p r)
    (scalarTrialW p r) (scalarTrialDeltaFactor p r)
noncomputable def scalarTrialInputCoefficient (p r : ℝ) : ℝ :=
  stationaryInputCoefficient (scalarUPower p r) (scalarCPower p r)
    (scalarTrialT p r) (scalarTrialR p r)
noncomputable def scalarTrialMultiplier (p r : ℝ) : ℝ :=
  stationaryTotalCoefficient (scalarAPower p) (scalarCPower p r)
    (scalarTrialT p r) (scalarTrialR p r)

theorem scalarTrial_positive {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    0 < scalarTrialParameter r ∧
      0 < scalarInputBase p r ∧ 0 < scalarPairBase p r ∧
      0 < scalarAPower p ∧ 0 < scalarUPower p r ∧ 0 < scalarCPower p r := by
  have ht : 0 < scalarTrialParameter r := by dsimp only [scalarTrialParameter]; linarith
  have hM : 0 < scalarInputBase p r := by
    dsimp only [scalarInputBase]
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg ht.le p)
  have hN : 0 < scalarPairBase p r := by
    dsimp only [scalarPairBase]
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0 p))
  exact ⟨ht, hM, hN, Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_pos_of_pos hM _, Real.rpow_pos_of_pos hN _⟩

theorem scalarTrial_power_bindings {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarTrialW p r = scalarAPower p / scalarUPower p r ∧
      scalarTrialDeltaFactor p r = 2 * scalarAPower p / scalarCPower p r := by
  have hp0 : 0 < p := by linarith
  rcases scalarTrial_positive hr0 hr15 with ⟨_ht, hM, hN, _ha, _hu, _hc⟩
  have he : -scalarTrialGamma p = 1 / p - 1 := by
    dsimp only [scalarTrialGamma]
    field_simp [hp0.ne']
    all_goals ring
  constructor
  · dsimp only [scalarTrialW, scalarAPower, scalarUPower]
    rw [Real.div_rpow hM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg hM.le, inv_div_inv]
  · dsimp only [scalarTrialDeltaFactor, scalarAPower, scalarCPower]
    have haPow : (3 : ℝ) ^ (-scalarTrialGamma p) = (3 : ℝ) ^ (1 / p) / 3 := by
      rw [he, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    rw [haPow, Real.rpow_neg hN.le, div_inv_eq_mul]
    ring

/-- The norm-moment inequality needed for weight order is paid by concavity on the actual powers. -/
theorem scalarTrial_lower_moment {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    (2 + scalarTrialT p r) / 3 ≤ scalarTrialW p r := by
  have hp0 : 0 < p := by linarith
  have hg0 : 0 ≤ scalarTrialGamma p := div_nonneg (by linarith) hp0.le
  have hg1 : scalarTrialGamma p ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have ht := (scalarTrial_positive (p := p) hr0 hr15).1
  have h := (Real.concaveOn_rpow hg0 hg1).2 zero_le_one
    (Real.rpow_nonneg ht.le p) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at h
  rw [← Real.rpow_mul ht.le] at h
  have he : p * scalarTrialGamma p = p - 1 := by
    dsimp only [scalarTrialGamma]
    field_simp [hp0.ne']
  rw [he] at h
  convert h using 1
  · dsimp only [scalarTrialT]
    ring
  · dsimp only [scalarTrialW, scalarInputBase]
    congr 1
    ring

theorem scalarTrial_weights {p r : ℝ} (hp : 27 / 10 ≤ p)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (hPhi : scalarTrialPhi p r = 0) :
    0 < scalarTrialInputCoefficient p r ∧
      scalarTrialMultiplier p r ∈ Ioo (0 : ℝ) 1 ∧
      scalarTrialInputCoefficient p r = 2 - scalarTrialMultiplier p r := by
  have hp1 : 1 < p := by linarith
  rcases scalarTrial_positive hr.le hr15 with ⟨ht, _hM, _hN, ha, hu, hc⟩
  have ht1 : scalarTrialParameter r ≤ 1 := by dsimp only [scalarTrialParameter]; linarith
  have hT0 : 0 < scalarTrialT p r := Real.rpow_pos_of_pos ht _
  have hT : scalarTrialT p r ≤ 1 - 2 * r := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show 1 ≤ p - 1 by linarith)
    simpa only [Real.rpow_one, scalarTrialT, scalarTrialParameter] using h
  have hb := scalarTrial_power_bindings hp1 hr.le hr15
  have hW := scalarTrial_lower_moment hp1 hr.le hr15
  rw [hb.1] at hW
  change stationaryScalarPhi (scalarTrialT p r) (scalarTrialR p r)
    (scalarTrialW p r) (scalarTrialDeltaFactor p r) = 0 at hPhi
  rw [hb.1, hb.2] at hPhi
  exact stationary_weights_of_lower_moment ha hu hc hT0 hr hr15 hT hp hW hPhi

end HlawkaSchatten.AboveExponent.Uniform
