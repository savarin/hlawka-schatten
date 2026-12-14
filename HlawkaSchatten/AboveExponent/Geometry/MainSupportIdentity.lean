/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates

/-!
# Original common MAIN linear score

The fixed mixing vector combines the two actual expressions for every
pair length. Only the distinguished T diagonal has a negative sign.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.mainColumnLinearScore {p : ℝ} (Y : SharpTriple p)
    (theta : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  theta i * Y.columnTotalRatio i i +
    ∑ j, lpNorm p (Y.inputs j) * (if j = i then theta i else 1 - theta i) *
      (if i = 2 ∧ j = 2 then -Y.columnAbsRatio i i j else Y.columnAbsRatio i i j)

/-- Each original common linear column score is exactly its own actual pair length. -/
theorem SharpTriple.main_column_linear_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (theta : Fin 3 → ℝ) (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) (i : Fin 3) :
    Y.mainColumnLinearScore theta i = lpNorm p (stationarityPair Y.inputs i) := by
  have h0 := Y.column_head_lengths hp 0 0 false (hw 0) hD0 (by simp)
  have h1 := Y.column_head_lengths hp 1 1 false (hw 1) hD1 (by simp)
  have h2 := Y.column_head_lengths hp 2 2 true (hw 2) hT (fun _ => hhead)
  change lpNorm p (stationarityPair Y.inputs 0) = Y.columnTotalRatio 0 0 +
      (1 : ℝ) * lpNorm p (Y.inputs 0) * Y.columnAbsRatio 0 0 0 ∧
    lpNorm p (stationarityPair Y.inputs 0) =
      lpNorm p (Y.inputs 1) * Y.columnAbsRatio 0 0 1 +
        lpNorm p (Y.inputs 2) * Y.columnAbsRatio 0 0 2 at h0
  change lpNorm p (stationarityPair Y.inputs 1) = Y.columnTotalRatio 1 1 +
      (1 : ℝ) * lpNorm p (Y.inputs 1) * Y.columnAbsRatio 1 1 1 ∧
    lpNorm p (stationarityPair Y.inputs 1) =
      lpNorm p (Y.inputs 2) * Y.columnAbsRatio 1 1 2 +
        lpNorm p (Y.inputs 0) * Y.columnAbsRatio 1 1 0 at h1
  change lpNorm p (stationarityPair Y.inputs 2) = Y.columnTotalRatio 2 2 +
      (-1 : ℝ) * lpNorm p (Y.inputs 2) * Y.columnAbsRatio 2 2 2 ∧
    lpNorm p (stationarityPair Y.inputs 2) =
      lpNorm p (Y.inputs 0) * Y.columnAbsRatio 2 2 0 +
        lpNorm p (Y.inputs 1) * Y.columnAbsRatio 2 2 1 at h2
  simp only [one_mul, neg_one_mul] at h0 h1 h2
  fin_cases i
  · simp [SharpTriple.mainColumnLinearScore, Fin.sum_univ_three]
    linear_combination -(theta 0 * h0.1 + (1 - theta 0) * h0.2)
  · simp [SharpTriple.mainColumnLinearScore, Fin.sum_univ_three]
    linear_combination -(theta 1 * h1.1 + (1 - theta 1) * h1.2)
  · simp [SharpTriple.mainColumnLinearScore, Fin.sum_univ_three]
    linear_combination -(theta 2 * h2.1 + (1 - theta 2) * h2.2)

/-- Summing the SAME actual columns retains exactly the actual pair-norm sum. -/
theorem SharpTriple.main_linear_score_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (theta : Fin 3 → ℝ) (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) :
    (∑ i, Y.mainColumnLinearScore theta i) = ∑ i, lpNorm p (stationarityPair Y.inputs i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact Y.main_column_linear_identity hp theta hw hD0 hD1 hT hhead i

end HlawkaSchatten.AboveExponent
