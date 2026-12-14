/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.TProjectionDifference
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionAlgebra

/-!
# Actual original T projection domains and budget

Every projected coordinate is constructed from one actual column.
The original stationarity differences pay the smaller input caps.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.tProjectedTotal {p : ℝ} (Y : SharpTriple p)
    (i m : Fin 3) : ℝ := tProjectedPower (Y.columnAbsRatio i m i ^ (p - 1))
      (Y.columnTotalRatio i m ^ (p - 1))

noncomputable def SharpTriple.tProjectedInput {p : ℝ} (Y : SharpTriple p)
    (i m j : Fin 3) : ℝ := tProjectedPower (Y.columnAbsRatio i m i ^ (p - 1))
      (Y.columnAbsRatio i m j ^ (p - 1))

/-- All original projected entries have their closed unit domains at the SAME actual column. -/
theorem SharpTriple.t_column_projected_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) :
    Y.tProjectedTotal i m ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ j, Y.tProjectedInput i m j ∈ Set.Icc (0 : ℝ) 1 := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hr := Y.t_column_projection_diagonal hp i m hT hw hhead
  have hd := Y.column_head_domains hp i m true hw hT (fun _ => hhead)
  have ht := Y.t_column_ratio_domains hp i m hw hT hhead
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hleast : Y.columnAbsRatio i m i ≤ Y.columnTotalRatio i m := by
    simpa only [SharpTriple.columnAbsRatio, SharpTriple.columnTotalRatio, abs_of_pos hu]
      using ht.2.2.2.le
  have htotal := Real.rpow_le_rpow (hd.2.2.1 i).1 hleast hs.le
  have htotal1 : Y.columnTotalRatio i m ^ (p - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hd.2.1 (hd.2.2.2 rfl).1 hs.le
  refine ⟨tProjectedPower_mem hr.2 htotal htotal1, ?_⟩
  intro j
  have hj := Real.rpow_le_rpow (hd.2.2.1 i).1 ((hd.2.2.2 rfl).2 j) hs.le
  have hj1 : Y.columnAbsRatio i m j ^ (p - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (hd.2.2.1 j).1 (hd.2.2.1 j).2 hs.le
  exact tProjectedPower_mem hr.2 hj hj1

/-- The smaller projected input caps follow from actual own pair lengths and stationarity. -/
theorem SharpTriple.t_column_projected_input_cap {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.tProjectedInput i m j ≤ 1 / (2 - sharpReciprocal p) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hA : 0 < 2 - sharpReciprocal p := by
    linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have hd : 0 < Y.pairUnit i m := hw.trans hhead
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hrat : Y.columnAbsRatio i m i ≤ Y.pairUnit j m / Y.pairUnit i m := by
    simp only [SharpTriple.columnAbsRatio, abs_of_pos hu]
    exact (div_le_div_iff_of_pos_right hd).mpr (Y.t_column_pair_ge_least_input hp i m hT j)
  have hnonneg : 0 ≤ Y.columnAbsRatio i m i := by
    exact div_nonneg (abs_nonneg _) hd.le
  have hpow := Real.rpow_le_rpow hnonneg hrat hs.le
  have hdiff := Y.t_column_power_difference hp i m hT hw hhead j
  have hbound : (2 - sharpReciprocal p) *
      (Y.columnAbsRatio i m j ^ (p - 1) - Y.columnAbsRatio i m i ^ (p - 1)) ≤
        1 - Y.columnAbsRatio i m i ^ (p - 1) := by
    linarith only [hpow, hdiff]
  exact tProjectedPower_input_cap (Y.t_column_projection_diagonal hp i m hT hw hhead).2 hA hbound

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

/-- The actual T projection has precisely the original three-entry angular budget. -/
theorem SharpTriple.t_column_projected_budget {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) :
    sharpReciprocal p * Y.tProjectedTotal i m +
      (2 - sharpReciprocal p) *
        (Y.tProjectedInput i m (projectionNext i) + Y.tProjectedInput i m (projectionPrev i)) = 2 := by
  have hr := Y.t_column_projection_diagonal hp i m hT hw hhead
  have hraw := Y.t_column_angular_budget hp i m hw hT hhead
  have hu (j : Fin 3) : 0 < Y.inputUnit j m := div_pos (hT.1 j) (Y.input_pos j)
  have hbudget : sharpReciprocal p * Y.columnTotalRatio i m ^ (p - 1) +
      (2 - sharpReciprocal p) *
        (Y.columnAbsRatio i m (projectionNext i) ^ (p - 1) +
          Y.columnAbsRatio i m (projectionPrev i) ^ (p - 1) -
            Y.columnAbsRatio i m i ^ (p - 1)) = 2 := by
    rw [sum_cyclic (fun j => (Y.inputUnit j m / Y.pairUnit i m) ^ (p - 1)) i] at hraw
    simp only [SharpTriple.columnTotalRatio, SharpTriple.columnAbsRatio, abs_of_pos (hu _)]
    nlinarith only [hraw]
  exact tProjectedPower_budget hr.2 hbudget

end HlawkaSchatten.AboveExponent
