/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates
public import HlawkaSchatten.AboveExponent.Checks.MainLowActualPowers

/-! # Same actual D-column pair in both original varying-g expressions -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def SharpTriple.dddColumnArguments {p : ℝ} (Y : SharpTriple p) (i : Fin 3) : Fin 4 → ℝ :=
  ![Y.columnTotalRatio i i^(p-1),Y.columnAbsRatio i i i^(p-1),
    Y.columnAbsRatio i i (projectionNext i)^(p-1),Y.columnAbsRatio i i (projectionPrev i)^(p-1)]

/-- Both original pair forms belong to the SAME actual own-norm and angular data. -/
theorem SharpTriple.ddd_column_pair_forms {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0<stationarityTotal Y.inputs i) (hD : Y.IsDColumn i i) :
    Y.dddColumnArguments i 0^(1/(p-1))+
      lpNorm p (Y.inputs i)*Y.dddColumnArguments i 1^(1/(p-1))=lpNorm p (stationarityPair Y.inputs i) ∧
    lpNorm p (Y.inputs (projectionNext i))*Y.dddColumnArguments i 2^(1/(p-1))+
      lpNorm p (Y.inputs (projectionPrev i))*Y.dddColumnArguments i 3^(1/(p-1))=
        lpNorm p (stationarityPair Y.inputs i) := by
  have hs : 0<p-1 := by linarith only [two_lt_criticalExponent,hp]
  have hd := Y.column_head_domains hp i i false hw hD (by simp)
  have hc := Y.column_head_lengths hp i i false hw hD (by simp)
  change lpNorm p (stationarityPair Y.inputs i)=Y.columnTotalRatio i i+
      (1:ℝ)*lpNorm p (Y.inputs i)*Y.columnAbsRatio i i i ∧
    lpNorm p (stationarityPair Y.inputs i)=
      lpNorm p (Y.inputs (projectionNext i))*Y.columnAbsRatio i i (projectionNext i)+
      lpNorm p (Y.inputs (projectionPrev i))*Y.columnAbsRatio i i (projectionPrev i) at hc
  simp only [one_mul] at hc
  have h0 := (low_actual_power_reconstruction hs hd.2.1).1
  have h1 := (low_actual_power_reconstruction hs (hd.2.2.1 i).1).1
  have h2 := (low_actual_power_reconstruction hs (hd.2.2.1 (projectionNext i)).1).1
  have h3 := (low_actual_power_reconstruction hs (hd.2.2.1 (projectionPrev i)).1).1
  constructor
  · change (Y.columnTotalRatio i i^(p-1))^(1/(p-1))+
      lpNorm p (Y.inputs i)*(Y.columnAbsRatio i i i^(p-1))^(1/(p-1))=_
    rw [h0,h1]
    exact hc.1.symm
  · change lpNorm p (Y.inputs (projectionNext i))*(Y.columnAbsRatio i i (projectionNext i)^(p-1))^(1/(p-1))+
      lpNorm p (Y.inputs (projectionPrev i))*(Y.columnAbsRatio i i (projectionPrev i)^(p-1))^(1/(p-1))=_
    rw [h2,h3]
    exact hc.2.symm

/-- The original pair upper bound uses the same complementary own norms. -/
theorem SharpTriple.ddd_column_pair_upper {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0<stationarityTotal Y.inputs i) (hD : Y.IsDColumn i i) :
    lpNorm p (stationarityPair Y.inputs i) ≤
      lpNorm p (Y.inputs (projectionNext i))+lpNorm p (Y.inputs (projectionPrev i)) := by
  have hd := Y.column_head_domains hp i i false hw hD (by simp)
  have hc := Y.column_head_lengths hp i i false hw hD (by simp)
  change _ ∧ lpNorm p (stationarityPair Y.inputs i)=
    lpNorm p (Y.inputs (projectionNext i))*Y.columnAbsRatio i i (projectionNext i)+
    lpNorm p (Y.inputs (projectionPrev i))*Y.columnAbsRatio i i (projectionPrev i) at hc
  rw [hc.2]
  have h2 := mul_le_mul_of_nonneg_left (hd.2.2.1 (projectionNext i)).2 (Y.input_pos (projectionNext i)).le
  have h3 := mul_le_mul_of_nonneg_left (hd.2.2.1 (projectionPrev i)).2 (Y.input_pos (projectionPrev i)).le
  simpa only [mul_one] using add_le_add h2 h3

end HlawkaSchatten.AboveExponent
