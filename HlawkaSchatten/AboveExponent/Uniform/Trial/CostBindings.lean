/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms
public import HlawkaSchatten.AboveExponent.Cyclic.CostValues

/-! The actual cyclic cost and slope vanish on the same positive scalar root. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem gradient_nonnegative {p x : ℝ} (hp : 2 < p) (hx : 0 ≤ x) :
    powerGradient p x = x ^ (p - 1) := by
  by_cases hx0 : x = 0
  · simp [hx0, powerGradient, Real.zero_rpow (ne_of_gt (by linarith : 0 < p - 1))]
  unfold powerGradient
  rw [abs_of_nonneg hx, ← Real.rpow_add_one hx0]
  congr 1
  ring

theorem scalarCyclicA_eq (p r : ℝ) :
    cyclicA p (scalarTrialParameter r) = scalarInputRoot p r := by
  unfold cyclicA scalarInputRoot scalarInputBase
  rw [add_comm]

theorem scalarCyclicB_eq {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    cyclicB p (scalarTrialParameter r) = 2 * scalarPairRoot p r := by
  have hN := (scalarTrial_positive (p := p) hr0 hr15).2.2.1
  have he : 1 - scalarTrialParameter r = 2 * r := by dsimp only [scalarTrialParameter]; ring
  have htwo : (0 : ℝ) ≤ 2 * r := mul_nonneg (by norm_num) hr0
  unfold cyclicB
  rw [he, abs_of_nonneg htwo, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0]
  have hb : 2 * ((2 : ℝ) ^ p * r ^ p) + (2 : ℝ) ^ p =
      (2 : ℝ) ^ p * scalarPairBase p r := by dsimp only [scalarPairBase]; ring
  rw [hb, Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p) hN.le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hp.ne', Real.rpow_one]
  rfl

theorem scalarCyclic_pair_slope {p r : ℝ} (hp : 2 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    2 * powerGradient p (1 - scalarTrialParameter r) /
        cyclicB p (scalarTrialParameter r) ^ (p - 1) =
      2 * scalarTrialR p r * scalarCPower p r := by
  have hp0 : 0 < p := by linarith
  have hN := (scalarTrial_positive (p := p) hr0 hr15).2.2.1
  have hn : 0 < scalarPairRoot p r := Real.rpow_pos_of_pos hN _
  have htwo : (0 : ℝ) ≤ 2 * r := mul_nonneg (by norm_num) hr0
  have he : 1 - scalarTrialParameter r = 2 * r := by dsimp only [scalarTrialParameter]; ring
  rw [he, gradient_nonnegative hp htwo, scalarCyclicB_eq hp0 hr0 hr15,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le]
  have hu : 1 / scalarPairRoot p r ^ (p - 1) = scalarCPower p r :=
    scalar_root_pred_inverse hp0 hN
  rw [← hu]
  dsimp only [scalarTrialR]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p - 1)).ne',
    (Real.rpow_pos_of_pos hn (p - 1)).ne']
  <;> ring

theorem scalarCyclic_slope_binding {p r : ℝ} (hp : 2 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (mu : ℝ) :
    cyclicCostSlope p mu (scalarTrialParameter r) =
      (2 - mu) * scalarTrialT p r * scalarUPower p r - mu * scalarAPower p +
        2 * scalarTrialR p r * scalarCPower p r := by
  have hp0 : 0 < p := by linarith
  have hM := (scalarTrial_positive (p := p) hr0 hr15).2.1
  have hu : 1 / cyclicA p (scalarTrialParameter r) ^ (p - 1) = scalarUPower p r := by
    rw [scalarCyclicA_eq]
    exact scalar_root_pred_inverse hp0 hM
  have ha : mu * (3 : ℝ) ^ (1 / p) / 3 = mu * scalarAPower p := by
    rw [scalarAPower_eq hp0]
    ring
  unfold cyclicCostSlope
  rw [scalarCyclic_pair_slope hp hr0 hr15, ha, div_eq_mul_one_div, hu]
  rfl

theorem scalarCyclic_cost_binding {p r : ℝ} (hp : 0 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (mu : ℝ) :
    cyclicCostPerInput p mu (scalarTrialParameter r) =
      (2 - mu) * scalarInputRoot p r +
        mu * scalarAPower p * (2 - scalarTrialParameter r) - 2 * scalarPairRoot p r := by
  unfold cyclicCostPerInput
  rw [scalarCyclicA_eq, scalarCyclicB_eq hp hr0 hr15, scalarAPower_eq hp]
  ring

/-- This is the actual used cost/slope implication, not a second selected root. -/
theorem scalarTrial_jet {p r : ℝ} (hp : 27 / 10 ≤ p)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (hPhi : scalarTrialPhi p r = 0) :
    cyclicCostPerInput p (scalarTrialMultiplier p r) (scalarTrialParameter r) = 0 ∧
      cyclicCostSlope p (scalarTrialMultiplier p r) (scalarTrialParameter r) = 0 := by
  have hp2 : 2 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hweights := scalarTrial_weights hp hr hr15 hPhi
  rcases scalarTrial_positive (p := p) hr.le hr15 with ⟨_ht, _hM, _hN, ha, hu, _hc⟩
  have hTp : 0 < 1 + scalarTrialT p r := by
    have ht : 0 < scalarTrialT p r :=
      Real.rpow_pos_of_pos (scalarTrial_positive (p := p) hr.le hr15).1 _
    linarith
  have he := stationaryScalar_equations (c := scalarCPower p r)
    ha hu hTp (scalarTrialR p r)
  change scalarTrialInputCoefficient p r * scalarTrialT p r * scalarUPower p r -
      scalarTrialMultiplier p r * scalarAPower p + 2 * scalarTrialR p r * scalarCPower p r = 0 ∧
    scalarTrialInputCoefficient p r * scalarUPower p r + scalarTrialMultiplier p r * scalarAPower p -
      (1 + scalarTrialR p r) * scalarCPower p r = 0 at he
  rw [hweights.2.2] at he
  have hslope : cyclicCostSlope p (scalarTrialMultiplier p r) (scalarTrialParameter r) = 0 := by
    rw [scalarCyclic_slope_binding hp2 hr.le hr15]
    exact he.1
  constructor
  · rw [scalarCyclic_cost_binding hp0 hr.le hr15,
      (scalarRoot_euler_bindings hp1 hr.le hr15).1,
      (scalarRoot_euler_bindings hp1 hr.le hr15).2]
    dsimp only [scalarTrialParameter] at he ⊢
    linear_combination (1 - 2 * r) * he.1 + 2 * he.2
  · exact hslope

end HlawkaSchatten.AboveExponent.Uniform
