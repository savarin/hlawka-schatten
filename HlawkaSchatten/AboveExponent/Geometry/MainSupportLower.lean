/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainSupportIdentity
public import HlawkaSchatten.AboveExponent.Geometry.MainRowBudgets
public import HlawkaSchatten.AboveExponent.Geometry.MainTLinearBudget

/-!
# Original actual MAIN lower support

All four row bonuses and the extra signed T row use the same actual
heads and input lengths before projection or choice of angular duals.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.mainTRowBonus {p : ℝ} (Y : SharpTriple p) (e : Fin 4 → ℝ) : ℝ :=
  e 0 * (∑ m, min 1 (Y.columnTotalRatio m m ^ p)) +
    e 1 * (∑ m, min 1 (Y.columnAbsRatio m m 0 ^ p)) +
    e 2 * (∑ m, min 1 (Y.columnAbsRatio m m 1 ^ p)) +
    e 3 * (min 1 (Y.columnAbsRatio 0 0 2 ^ p) + min 1 (Y.columnAbsRatio 1 1 2 ^ p))

noncomputable def SharpTriple.mainTActualScore {p : ℝ} (Y : SharpTriple p)
    (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ) : ℝ :=
  (∑ i, Y.mainColumnLinearScore theta i) + Y.mainTRowBonus e +
    u * (Y.columnAbsRatio 0 0 2 + Y.columnAbsRatio 1 1 2 - Y.columnAbsRatio 2 2 2)

/-- All four original row bonuses pay their full common weight sum on the SAME sharp triple. -/
theorem SharpTriple.main_t_row_bonus_lower {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (e : Fin 4 → ℝ) (he : ∀ j, 0 ≤ e j)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (hT : Y.IsTColumn 2 2) : (∑ j, e j) ≤ Y.mainTRowBonus e := by
  have h0 := mul_le_mul_of_nonneg_left (Y.main_total_row_budget hp hw hlabel hhead) (he 0)
  have h1 := mul_le_mul_of_nonneg_left (Y.main_input_row_budget hp hw hlabel hhead 0) (he 1)
  have h2 := mul_le_mul_of_nonneg_left (Y.main_input_row_budget hp hw hlabel hhead 1) (he 2)
  have h3 := mul_le_mul_of_nonneg_left (Y.main_t_omitted_row_budget hp hw hlabel hhead hT) (he 3)
  simp only [mul_one] at h0 h1 h2 h3
  simp only [Fin.sum_univ_four, SharpTriple.mainTRowBonus]
  linarith only [h0, h1, h2, h3]

/-- The original pre-projection support pays the actual pair sum and every original bonus. -/
theorem SharpTriple.main_t_actual_support_lower {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ)
    (he : ∀ j, 0 ≤ e j) (hu : 0 ≤ u)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2) :
    (∑ i, lpNorm p (stationarityPair Y.inputs i)) + (∑ j, e j) + u ≤
      Y.mainTActualScore theta e u := by
  have hlinear := Y.main_linear_score_identity hp theta hw hD0 hD1 hT (hhead 2 hT)
  have hbonus := Y.main_t_row_bonus_lower hp e he hw hlabel hhead hT
  have hextra := mul_le_mul_of_nonneg_left
    (Y.main_t_extra_linear_budget hp hw hD0 hD1 hT (hhead 2 hT)).le hu
  simp only [mul_one] at hextra
  unfold SharpTriple.mainTActualScore
  rw [hlinear]
  linarith only [hbonus, hextra]

end HlawkaSchatten.AboveExponent
