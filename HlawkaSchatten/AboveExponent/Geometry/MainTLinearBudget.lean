/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates

/-!
# The original extra T-row linear budget

The same sharp cost and all three actual pair-length representations
pay the extra signed linear constraint before any projection or dual weights.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

/-- The original extra T-row linear budget is strict on the actual one-T sharp triple. -/
theorem SharpTriple.main_t_extra_linear_budget {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) :
    1 < Y.columnAbsRatio 0 0 2 + Y.columnAbsRatio 1 1 2 - Y.columnAbsRatio 2 2 2 := by
  let a := lpNorm p (Y.inputs 0)
  let b := lpNorm p (Y.inputs 1)
  let m := lpNorm p (Y.inputs 2)
  let X := Y.columnAbsRatio 0 0 2
  let Z := Y.columnAbsRatio 1 1 2
  let h := Y.columnAbsRatio 2 2 2
  have hPsum : (∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)) =
      pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev, pairSizeSum,
      add_comm, add_left_comm, add_assoc]
  have hcost := Y.cost_eq
  rw [Y.total_one, mul_one] at hcost
  have hreserve := mul_pos (sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2)
    (sub_pos.mpr Y.input_sum_gt_one)
  have hglobal : 1 + (a + b + m) <
      lpNorm p (stationarityPair Y.inputs 0) + lpNorm p (stationarityPair Y.inputs 1) +
        lpNorm p (stationarityPair Y.inputs 2) := by
    rw [← hPsum] at hcost
    simp only [Fin.sum_univ_three, inputSizeSum] at hcost hreserve
    change 0 < (1 - sharpReciprocal p) * (a + b + m - 1) at hreserve
    change lpNorm p (stationarityPair Y.inputs 0) + lpNorm p (stationarityPair Y.inputs 1) +
      lpNorm p (stationarityPair Y.inputs 2) = (2 - sharpReciprocal p) * (a + b + m) +
        sharpReciprocal p at hcost
    nlinarith only [hcost, hreserve]
  have hrow0 := Y.column_head_lengths hp 0 0 false (hw 0) hD0 (by simp)
  have hrow1 := Y.column_head_lengths hp 1 1 false (hw 1) hD1 (by simp)
  have hrow2 := Y.column_head_lengths hp 2 2 true (hw 2) hT (fun _ => hhead)
  have hcap0 := (Y.d_column_input_ratio_domains hp 0 0 (hw 0) hD0 1).2.le
  have hcap1 := (Y.d_column_input_ratio_domains hp 1 1 (hw 1) hD1 0).2.le
  have hv := (Y.t_column_ratio_domains hp 2 2 (hw 2) hT hhead).1.2.le
  have hP0 : lpNorm p (stationarityPair Y.inputs 0) ≤ b + m * X := by
    have he := hrow0.2
    change lpNorm p (stationarityPair Y.inputs 0) = b * Y.columnAbsRatio 0 0 1 + m * X at he
    have hh := mul_le_mul_of_nonneg_left hcap0 (Y.input_pos 1).le
    change b * Y.columnAbsRatio 0 0 1 ≤ b * 1 at hh
    nlinarith only [he, hh]
  have hP1 : lpNorm p (stationarityPair Y.inputs 1) ≤ a + m * Z := by
    have he := hrow1.2
    change lpNorm p (stationarityPair Y.inputs 1) = m * Z + a * Y.columnAbsRatio 1 1 0 at he
    have hh := mul_le_mul_of_nonneg_left hcap1 (Y.input_pos 0).le
    change a * Y.columnAbsRatio 1 1 0 ≤ a * 1 at hh
    nlinarith only [he, hh]
  have hP2 : lpNorm p (stationarityPair Y.inputs 2) ≤ 1 - m * h := by
    have he := hrow2.1
    change lpNorm p (stationarityPair Y.inputs 2) = Y.columnTotalRatio 2 2 + (-1) * m * h at he
    change Y.columnTotalRatio 2 2 ≤ 1 at hv
    nlinarith only [he, hv]
  change 1 < X + Z - h
  apply (mul_lt_mul_iff_right₀ (Y.input_pos 2)).mp
  change m * 1 < m * (X + Z - h)
  nlinarith only [hglobal, hP0, hP1, hP2]

end HlawkaSchatten.AboveExponent
