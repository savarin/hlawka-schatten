/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherSideData
public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherSupportCells
public import HlawkaSchatten.AboveExponent.Calculus.OneTSideFamily

/-!
# Real soundness of the original side coefficient data

The actual ten literal coefficient families and six N-power bounds
are consumed from their kernel checks, with no finite-check premise.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower

/-- Every original first family and each of the original first-four second families is admissible. -/
theorem side_family_domain (row : Fin 6) (second : Bool)
    (hsecond : second = true → row.val < 4) : SideCoefficientDomain (sideCoefficientsAt row second) := by
  have hm : (row, second) ∈ sideFamilies := by
    fin_cases row <;> cases second <;> norm_num [sideFamilies] at *
  have hg := (List.all_eq_true.mp all_side_family_guards) (row, second) hm
  exact of_decide_eq_true hg

/-- The original N bounds and clipping guards hold on every actual row, with their exact real exponent. -/
theorem side_row_real_guards (row : Fin 6) :
    let P := parameterAt row
    let N := sideNAt row
    0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5) ∧
      (N : ℝ) ≤ 2 * (P.h : ℝ) / (3 : ℝ) ^ ((P.U : ℝ) - 1) := by
  let P := parameterAt row
  let N := sideNAt row
  let q := P.U - 1
  have hr := (List.all_eq_true.mp all_side_row_guards) row (by simp)
  have hraw : (decide (0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5)) &&
      rootFence (RatBounds.point 3) q.num.natAbs q.den 0 (2 * P.h / N)) = true := by
    simpa only [sideRowCheck, P, N, q] using hr
  rcases Bool.and_eq_true_iff.mp hraw with ⟨hd, hf⟩
  have hdata : 0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5) := of_decide_eq_true hd
  refine ⟨hdata.1, hdata.2.1, hdata.2.2, ?_⟩
  have hP := support_parameter_domain row
  have hq : 0 ≤ q := by dsimp only [q]; linarith only [hP.1]
  have hbound := (rootFence_nonnegative_rat_sound hq hf
    (show Contains (RatBounds.point 3) (3 : ℝ) from ⟨by norm_num [RatBounds.point], by norm_num [RatBounds.point]⟩)).2
  have hqcast : (q : ℝ) = (P.U : ℝ) - 1 := by dsimp only [q]; push_cast; rfl
  rw [hqcast] at hbound
  push_cast at hbound
  have hN : (0 : ℝ) < N := by exact_mod_cast hdata.1
  have hp : 0 < (3 : ℝ) ^ ((P.U : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
  apply (le_div_iff₀ hp).mpr
  have hh := (le_div_iff₀ hN).mp hbound
  nlinarith only [hh]

/-- The original ten coefficient families pay the full real(d,t) domain, without a finite premise. -/
theorem side_family_actual (row : Fin 6) (second : Bool) (hsecond : second = true → row.val < 4)
    {d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let S := sideCoefficientsAt row second
    2 * d ^ 2 * ((S.a : ℝ) - ((S.b : ℝ) - (S.c : ℝ) * t) * d) * (1 - t ^ 2) <
      (S.D : ℝ) * (1 + d) ^ 2 := by
  let S := sideCoefficientsAt row second
  have hS : SideCoefficientDomain S := side_family_domain row second hsecond
  exact oneT_side_family_bound (A := (S.A : ℝ)) (B := (S.B : ℝ))
    (by exact_mod_cast hS.1) (by exact_mod_cast hS.2.1) (by exact_mod_cast hS.2.2.1)
    (by exact_mod_cast hS.2.2.2.1) (by exact_mod_cast hS.2.2.2.2.1)
    (by exact_mod_cast hS.2.2.2.2.2.1) (by exact_mod_cast hS.2.2.2.2.2.2.1)
    (by exact_mod_cast hS.2.2.2.2.2.2.2.1) (by exact_mod_cast hS.2.2.2.2.2.2.2.2) hd ht

end HlawkaSchatten.AboveExponent.Checks.HighFinal
