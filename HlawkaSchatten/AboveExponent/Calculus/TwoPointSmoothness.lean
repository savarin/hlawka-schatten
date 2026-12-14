/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.NormSquareLineUpper
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# The original two-point norm-square smoothness estimate

The path (c+t,c-t) never vanishes when c>0. Individual coordinates may
vanish or cross zero. The normalization and zero initial slope are paid.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction

/-- The original normalized two-point norm square is bounded across all coordinate-axis crossings. -/
theorem two_point_norm_square_upper {p c y : ℝ} (hp : 2 < p) (hc : 0 < c) (hy : 0 ≤ y) :
    lpNorm p (![c + y, c - y] : Fin 2 → ℝ) ^ 2 / ((2 : ℝ) ^ (1 / p)) ^ 2 ≤
      c ^ 2 + (p - 1) * y ^ 2 := by
  let v : Fin 2 → ℝ := ![c, c]
  let h : Fin 2 → ℝ := ![1, -1]
  have hp0 : 0 < p := by linarith only [hp]
  have hpath (t : ℝ) : v + t • h ≠ 0 := by
    intro hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    change c + t * 1 = 0 at h0
    change c + t * (-1) = 0 at h1
    nlinarith only [h0, h1, hc]
  have hvec : v + y • h = (![c + y, c - y] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [v, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hvconst : v = fun _ : Fin 2 => c := by ext i; fin_cases i <;> rfl
  have hvnorm : lpNorm p v = (2 : ℝ) ^ (1 / p) * c := by
    rw [hvconst, lpNorm_const hp0]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Real.norm_eq_abs, abs_of_pos hc]
  have hhnorm : lpNorm p h = (2 : ℝ) ^ (1 / p) := by
    norm_num [lpNorm, h, Fin.sum_univ_two]
  have hpair : powerPair p v h = 0 := by
    simp [powerPair, v, h, Fin.sum_univ_two]
  have hslope : normSlope p v h = 0 := by rw [normSlope, hpair, mul_zero]
  have hbound := norm_square_line_upper hp v h hy hpath
  rw [hvec, hvnorm, hhnorm, hslope] at hbound
  have hden : 0 < ((2 : ℝ) ^ (1 / p)) ^ 2 := sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hbound]

/-- Equivalent original two-point mean bound, with absolute values making every axis crossing explicit. -/
theorem two_point_power_mean_square_upper {p c y : ℝ} (hp : 2 < p) (hc : 0 < c) (hy : 0 ≤ y) :
    ((|c + y| ^ p + |c - y| ^ p) / 2) ^ (2 / p) ≤ c ^ 2 + (p - 1) * y ^ 2 := by
  have hp0 : 0 < p := by linarith only [hp]
  let S := |c + y| ^ p + |c - y| ^ p
  have hS : 0 ≤ S := add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN : lpNorm p (![c + y, c - y] : Fin 2 → ℝ) = S ^ (1 / p) := by
    simp only [lpNorm, Fin.sum_univ_two, Real.norm_eq_abs]
    rfl
  have hSpos : 0 < S := add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt (add_pos_of_pos_of_nonneg hc hy))) p)
    (Real.rpow_nonneg (abs_nonneg _) p)
  have hN2 : lpNorm p (![c + y, c - y] : Fin 2 → ℝ) ^ 2 = S ^ (2 / p) := by
    rw [hN, pow_two, ← Real.rpow_add hSpos]
    congr 1
    ring
  have hD : ((2 : ℝ) ^ (1 / p)) ^ 2 = (2 : ℝ) ^ (2 / p) := by
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hh := two_point_norm_square_upper hp hc hy
  rw [hN2, hD] at hh
  rw [Real.div_rpow hS (by norm_num : (0 : ℝ) ≤ 2)]
  exact hh

end HlawkaSchatten.AboveExponent.Calculus
