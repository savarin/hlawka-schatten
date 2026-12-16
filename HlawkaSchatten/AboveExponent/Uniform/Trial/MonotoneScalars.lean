/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms

/-! Transport the authored endpoint power enclosures to the actual scalar on the same bracket. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem scalarTrial_unit_bounds {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    0 < scalarTrialT p r ∧ scalarTrialT p r ≤ 1 ∧
      0 ≤ scalarTrialR p r ∧ scalarTrialR p r ≤ 1 ∧
      0 < scalarTrialW p r ∧ scalarTrialW p r ≤ 1 := by
  have ht0 := (scalarTrial_positive (p := p) hr0 hr15).1
  have ht1 : scalarTrialParameter r ≤ 1 := by
    dsimp only [scalarTrialParameter]
    linarith only [hr0]
  have he : 0 ≤ p - 1 := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hg0 : 0 ≤ scalarTrialGamma p := div_nonneg he hp0.le
  have htp : scalarTrialParameter r ^ p ≤ 1 :=
    Real.rpow_le_one ht0.le ht1 hp0.le
  have hM0 : 0 < scalarInputBase p r / 3 :=
    div_pos (scalarTrial_positive (p := p) hr0 hr15).2.1 (by norm_num)
  have hM1 : scalarInputBase p r / 3 ≤ 1 := by
    dsimp only [scalarInputBase]
    linarith only [htp]
  exact ⟨Real.rpow_pos_of_pos ht0 _, Real.rpow_le_one ht0.le ht1 he,
    Real.rpow_nonneg hr0 _, Real.rpow_le_one hr0 (by linarith only [hr15]) he,
    Real.rpow_pos_of_pos hM0 _, Real.rpow_le_one hM0.le hM1 hg0⟩

theorem scalarTrial_parameter_bracket {lower upper r : ℝ}
    (hrL : max 0 lower ≤ r) (hrU : r ≤ upper) :
    1 - 2 * upper ≤ scalarTrialParameter r ∧
      scalarTrialParameter r ≤ 1 - 2 * lower := by
  have hl : lower ≤ r := (le_max_right 0 lower).trans hrL
  dsimp only [scalarTrialParameter]
  constructor <;> linarith

theorem scalarTrial_T_bounds {p lower upper r Tlo Thi : ℝ}
    (hp : 1 < p) (hrL : max 0 lower ≤ r) (hrU : r ≤ upper)
    (hupper : upper ≤ 3 / 20)
    (hTlo : Tlo ≤ (1 - 2 * upper) ^ (p - 1))
    (hThi : (1 - 2 * lower) ^ (p - 1) ≤ Thi) :
    Tlo ≤ scalarTrialT p r ∧ scalarTrialT p r ≤ Thi := by
  have hr0 : 0 ≤ r := (le_max_left 0 lower).trans hrL
  have hr15 : r ≤ 3 / 20 := hrU.trans hupper
  have ht0 := (scalarTrial_positive (p := p) hr0 hr15).1
  have htL : 0 ≤ 1 - 2 * upper := by linarith only [hupper]
  have ht := scalarTrial_parameter_bracket hrL hrU
  have he : 0 ≤ p - 1 := by linarith only [hp]
  exact ⟨hTlo.trans (Real.rpow_le_rpow htL ht.1 he),
    (Real.rpow_le_rpow ht0.le ht.2 he).trans hThi⟩

/-- Endpoint products keep their actual signs; positivity is required only for the lower power base. -/
theorem scalarTrial_W_bounds {p lower upper r Tlo Thi Wlo Whi : ℝ}
    (hp : 1 < p) (hrL : max 0 lower ≤ r) (hrU : r ≤ upper)
    (hupper : upper ≤ 3 / 20)
    (hTlo : Tlo ≤ scalarTrialT p r) (hThi : scalarTrialT p r ≤ Thi)
    (hBase : 0 ≤ (2 + (1 - 2 * upper) * Tlo) / 3)
    (hWlo : Wlo ≤ ((2 + (1 - 2 * upper) * Tlo) / 3) ^ scalarTrialGamma p)
    (hWhi : ((2 + (1 - 2 * lower) * Thi) / 3) ^ scalarTrialGamma p ≤ Whi) :
    Wlo ≤ scalarTrialW p r ∧ scalarTrialW p r ≤ Whi := by
  have hr0 : 0 ≤ r := (le_max_left 0 lower).trans hrL
  have hr15 : r ≤ 3 / 20 := hrU.trans hupper
  have ht0 := (scalarTrial_positive (p := p) hr0 hr15).1
  have htL : 0 ≤ 1 - 2 * upper := by linarith only [hupper]
  have ht := scalarTrial_parameter_bracket hrL hrU
  have htH : 0 ≤ 1 - 2 * lower := ht0.le.trans ht.2
  have hT0 : 0 ≤ scalarTrialT p r := Real.rpow_nonneg ht0.le _
  have hprodL : (1 - 2 * upper) * Tlo ≤ scalarTrialParameter r * scalarTrialT p r :=
    (mul_le_mul_of_nonneg_left hTlo htL).trans
      (mul_le_mul_of_nonneg_right ht.1 hT0)
  have hprodH : scalarTrialParameter r * scalarTrialT p r ≤ (1 - 2 * lower) * Thi :=
    (mul_le_mul_of_nonneg_right ht.2 hT0).trans
      (mul_le_mul_of_nonneg_left hThi htH)
  have hM : scalarInputBase p r = 2 + scalarTrialParameter r * scalarTrialT p r := by
    exact congrArg (fun z : ℝ => 2 + z) (scalar_nonnegative_power_pred hp ht0.le)
  have hbaseL : (2 + (1 - 2 * upper) * Tlo) / 3 ≤ scalarInputBase p r / 3 := by
    rw [hM]
    linarith only [hprodL]
  have hbaseH : scalarInputBase p r / 3 ≤ (2 + (1 - 2 * lower) * Thi) / 3 := by
    rw [hM]
    linarith only [hprodH]
  have hp0 : 0 < p := by linarith only [hp]
  have hg0 : 0 ≤ scalarTrialGamma p := div_nonneg (by linarith only [hp]) hp0.le
  exact ⟨hWlo.trans (Real.rpow_le_rpow hBase hbaseL hg0),
    (Real.rpow_le_rpow (hBase.trans hbaseL) hbaseH hg0).trans hWhi⟩

end HlawkaSchatten.AboveExponent.Uniform
