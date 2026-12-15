/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! # Monotonicity of the normalized three-point power mean

Jensen at weights two-thirds and one-third keeps the literal vector
(1,1,t) and its normalization. No maximizing or sharp data are used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus

theorem three_point_mean_mono {t p₀ p₁ : ℝ} (ht : 0 ≤ t)
    (hp₀ : 0 < p₀) (hpp : p₀ ≤ p₁) :
    ((2 + t ^ p₀) / 3) ^ (1 / p₀) ≤ ((2 + t ^ p₁) / 3) ^ (1 / p₁) := by
  have hp₁ : 0 < p₁ := hp₀.trans_le hpp
  have hq : 1 ≤ p₁ / p₀ := (le_div_iff₀ hp₀).mpr (by simpa using hpp)
  have hj := (convexOn_rpow hq).2 (by norm_num : (0 : ℝ) ≤ 1)
    (Real.rpow_nonneg ht p₀) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hj
  have hprod : p₀ * (p₁ / p₀) = p₁ := by field_simp [hp₀.ne']
  rw [← Real.rpow_mul ht, hprod] at hj
  have h₀ : (2 / 3 : ℝ) * 1 + (1 / 3) * t ^ p₀ = (2 + t ^ p₀) / 3 := by ring
  have h₁ : (2 / 3 : ℝ) * 1 + (1 / 3) * t ^ p₁ = (2 + t ^ p₁) / 3 := by ring
  rw [h₀, h₁] at hj
  have hb : 0 ≤ (2 + t ^ p₀) / 3 := by positivity
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hb (p₁ / p₀)) hj
    (one_div_pos.mpr hp₁).le
  have he : (p₁ / p₀) * (1 / p₁) = 1 / p₀ := by field_simp [hp₀.ne', hp₁.ne']
  rw [← Real.rpow_mul hb, he] at hh
  exact hh

theorem three_point_root_ratio_antitone {t p₀ p₁ : ℝ} (ht : 0 ≤ t)
    (hp₀ : 0 < p₀) (hpp : p₀ ≤ p₁) :
    (3 : ℝ) ^ (1 / p₁) / (2 + t ^ p₁) ^ (1 / p₁) ≤
      (3 : ℝ) ^ (1 / p₀) / (2 + t ^ p₀) ^ (1 / p₀) := by
  have he (p : ℝ) :
      (3 : ℝ) ^ (1 / p) / (2 + t ^ p) ^ (1 / p) =
        1 / (((2 + t ^ p) / 3) ^ (1 / p)) := by
    rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 2 + t ^ p) (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [one_div_div, one_mul]
  rw [he p₁, he p₀]
  have hm : 0 < ((2 + t ^ p₀) / 3) ^ (1 / p₀) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact one_div_le_one_div_of_le hm (three_point_mean_mono ht hp₀ hpp)

end HlawkaSchatten.AboveExponent.Calculus
