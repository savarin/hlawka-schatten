/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! The low-row upper small power is a closed exponent chord and a positive-base tangent. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem rpow_exponent_chord {b y : ℝ} (hb : 0 < b) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (a c : ℝ) :
    b ^ ((1 - y) * a + y * c) ≤ (1 - y) * b ^ a + y * b ^ c := by
  have h := convexOn_exp.2 (mem_univ (a * Real.log b)) (mem_univ (c * Real.log b))
    (sub_nonneg.mpr hy1) hy0 (show (1 - y) + y = 1 by ring)
  simp only [smul_eq_mul] at h
  have ha : Real.exp (a * Real.log b) = b ^ a := by rw [Real.rpow_def_of_pos hb, mul_comm]
  have hc : Real.exp (c * Real.log b) = b ^ c := by rw [Real.rpow_def_of_pos hb, mul_comm]
  have hl : Real.exp ((1 - y) * (a * Real.log b) + y * (c * Real.log b)) =
      b ^ ((1 - y) * a + y * c) := by
    rw [Real.rpow_def_of_pos hb]
    congr 1
    ring
  rw [ha, hc, hl] at h
  exact h

theorem concave_power_tangent {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    b ^ gamma ≤ a ^ (gamma - 1) * (gamma * b + (1 - gamma) * a) := by
  have hratio : 0 < b / a := div_pos hb ha
  have h := rpow_one_add_le_one_add_mul_self (s := b / a - 1) (by linarith) hg0 hg1
  rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb.le ha.le] at h
  have hpow : 0 < a ^ gamma := Real.rpow_pos_of_pos ha _
  have hm := mul_le_mul_of_nonneg_left h hpow.le
  have hcancel : a ^ gamma * (b ^ gamma / a ^ gamma) = b ^ gamma := by
    rw [mul_comm, div_mul_cancel₀ _ hpow.ne']
  have hscale : a ^ gamma = a ^ (gamma - 1) * a := by
    rw [← Real.rpow_add_one ha.ne']
    congr 1
    ring
  have hr : a ^ gamma * (1 + gamma * (b / a - 1)) =
      a ^ (gamma - 1) * (gamma * b + (1 - gamma) * a) := by
    rw [hscale]
    field_simp [ha.ne']
    <;> ring
  rw [hcancel, hr] at hm
  exact hm

theorem low_power_fixed_tangent : (7 / 200 : ℝ) ^ (-(3 / 10 : ℝ)) < 1367 / 500 := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 200) _)
    (by norm_num : (0 : ℝ) ≤ 1367 / 500) (by norm_num : (0 : ℝ) < 10)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 200)]
  norm_num [Real.rpow_neg, Real.rpow_natCast]

noncomputable def lowPowerBetaUpper (p b : ℝ) : ℝ :=
  let y := (3 - p) / (3 / 10 : ℝ)
  (1 - y) * b + y * (1367 / 500 : ℝ) * ((7 / 10 : ℝ) * b + (3 / 10 : ℝ) * (7 / 200))

theorem low_power_beta_upper {p r b : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 3) (hr : 0 ≤ r) (hrb : r ≤ b) (hb : 0 < b) :
    r ^ (p - 2) ≤ lowPowerBetaUpper p b := by
  let y : ℝ := (3 - p) / (3 / 10 : ℝ)
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith only [hpU]
  have hy1 : y ≤ 1 := by dsimp only [y]; linarith only [hpL]
  have hc := rpow_exponent_chord hb hy0 hy1 (1 : ℝ) (7 / 10 : ℝ)
  have he : (1 - y) * (1 : ℝ) + y * (7 / 10 : ℝ) = p - 2 := by dsimp only [y]; ring
  rw [he, Real.rpow_one] at hc
  have ht := concave_power_tangent (by norm_num : (0 : ℝ) < 7 / 200) hb
    (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 1)
  have ht' : b ^ (7 / 10 : ℝ) ≤
      (1367 / 500 : ℝ) * ((7 / 10 : ℝ) * b + (3 / 10 : ℝ) * (7 / 200)) := by
    rw [show (7 / 10 : ℝ) - 1 = -(3 / 10 : ℝ) by norm_num,
      show 1 - (7 / 10 : ℝ) = (3 / 10 : ℝ) by norm_num] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right low_power_fixed_tangent.le
      (show 0 ≤ (7 / 10 : ℝ) * b + (3 / 10 : ℝ) * (7 / 200) by positivity))
  have hc' := hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' hy0))
  have hmono := Real.rpow_le_rpow hr hrb (show 0 ≤ p - 2 by linarith)
  refine hmono.trans (hc'.trans_eq ?_)
  dsimp only [lowPowerBetaUpper, y]
  ring

theorem low_power_upper {p r b : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 3) (hr : 0 ≤ r) (hrb : r ≤ b) (hb : 0 < b) :
    r ^ (p - 1) ≤ b * lowPowerBetaUpper p b := by
  have hm := Real.rpow_le_rpow hr hrb (show 0 ≤ p - 1 by linarith)
  have hb' := low_power_beta_upper hpL hpU hb.le le_rfl hb
  have hp : b ^ (p - 1) = b * b ^ (p - 2) := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hb.ne']
    ring
  rw [hp] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hb' hb.le)

end HlawkaSchatten.AboveExponent.Uniform
