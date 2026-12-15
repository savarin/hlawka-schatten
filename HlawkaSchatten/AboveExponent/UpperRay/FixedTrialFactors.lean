/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialFactorIdentities
public import HlawkaSchatten.AboveExponent.Calculus.ThreePointMean

/-! # Decrease of both literal fixed-trial factors

The first factor uses its actual exponential excess. Jensen for the
normalized (1,1,.73) power mean pays the second factor.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.AboveExponent.Calculus Set

theorem firstFactor_antitone : AntitoneOn firstFactor (Ici (17 / 4 : ℝ)) := by
  intro a ha b hb hab
  rw [firstFactor_eq_one_add_extra hb, firstFactor_eq_one_add_extra ha]
  have h := extra_antitone ha hb hab
  linarith only [h]

theorem secondFactor_antitone : AntitoneOn secondFactor (Ici (17 / 4 : ℝ)) := by
  intro a ha b hb hab
  have haL : (17 / 4 : ℝ) ≤ a := ha
  have ha0 : 0 < a := by linarith only [haL]
  have hr : (3 : ℝ) ^ (1 / b) / cyclicA b (73 / 100 : ℝ) ≤
      (3 : ℝ) ^ (1 / a) / cyclicA a (73 / 100 : ℝ) := by
    simpa only [cyclicA, add_comm] using three_point_root_ratio_antitone
      (by norm_num : (0 : ℝ) ≤ 73 / 100) ha0 hab
  have hd : 3 - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / a) / cyclicA a (73 / 100 : ℝ) ≤
      3 - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / b) / cyclicA b (73 / 100 : ℝ) := by
    simp only [mul_div_assoc]
    linarith only [hr]
  exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
    (second_denominator_pos ha) hd

theorem firstFactor_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) : 0 < firstFactor p := by
  rw [firstFactor_eq_one_add_extra hp]
  have h := extra_pos hp
  linarith only [h]

theorem secondFactor_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) : 0 < secondFactor p :=
  div_pos (by norm_num) (second_denominator_pos hp)

theorem envelope_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) : 0 < envelope p :=
  mul_pos (firstFactor_pos hp) (secondFactor_pos hp)

theorem envelope_antitone : AntitoneOn envelope (Ici (17 / 4 : ℝ)) := by
  intro a ha b hb hab
  exact mul_le_mul (firstFactor_antitone ha hb hab) (secondFactor_antitone ha hb hab)
    (secondFactor_pos hb).le (firstFactor_pos ha).le

theorem base_antitone : AntitoneOn base (Ici (17 / 4 : ℝ)) := by
  intro a ha b _hb hab
  have haL : (17 / 4 : ℝ) ≤ a := ha
  have ha0 : 0 < a := by linarith only [haL]
  have hi : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha0 hab
  have hn : -(1 / a) ≤ -(1 / b) := neg_le_neg hi
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn
  unfold base
  linarith only [hpow]

end HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
