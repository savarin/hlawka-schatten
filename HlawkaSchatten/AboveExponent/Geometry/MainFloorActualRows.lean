/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.DDDActualBonuses
public import HlawkaSchatten.AboveExponent.Geometry.DDDInterpolationSign
public import HlawkaSchatten.AboveExponent.Geometry.DDDColumnPairForms
public import HlawkaSchatten.AboveExponent.Checks.MainFloorDecomposition
/-! # SAME actual angular rows for the full original floor functional -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.floorPowerRows {p : ℝ} (Y : SharpTriple p) : Fin 3 → Fin 4 → ℝ :=
  fun i j => Y.dddPowerRows j i

theorem SharpTriple.floor_rows_nonneg {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) (j : Fin 4) : 0 ≤ Y.floorPowerRows i j :=
  Y.ddd_power_rows_nonneg hp hw hD j i

theorem SharpTriple.floor_rows_input_le_one {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i j : Fin 3) : Y.floorPowerRows i j.succ ≤ 1 := by
  have hC := (Y.d_column_charged_ratios_lt_one hp i i (hw i) (hD i)).2 j
  have h1 : 1 ≤ 2-sharpReciprocal p := by linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have hY := Y.floor_rows_nonneg hp hw hD i j.succ
  have he : Y.floorPowerRows i j.succ=Y.columnAbsRatio i i j^(p-1) := by
    fin_cases j <;> rfl
  dsimp only [SharpTriple.columnAbsRatio] at he
  rw [← he] at hC
  have h := mul_le_mul_of_nonneg_right h1 hY
  nlinarith only [h,hC]

theorem SharpTriple.floor_rows_budget {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i) :
    sharpReciprocal p*(∑ i,Y.floorPowerRows i 0)+(2-sharpReciprocal p)*
      (∑ i,(Y.floorPowerRows i 1+Y.floorPowerRows i 2+Y.floorPowerRows i 3))=6 := by
  have h0 := Y.d_column_angular_budget hp 0 0 (hw 0) (hD 0)
  have h1 := Y.d_column_angular_budget hp 1 1 (hw 1) (hD 1)
  have h2 := Y.d_column_angular_budget hp 2 2 (hw 2) (hD 2)
  simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
  change sharpReciprocal p*(_+_+_)+(2-sharpReciprocal p)*(_+_+_)=6
  dsimp only [SharpTriple.floorPowerRows,SharpTriple.dddPowerRows]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  dsimp only [SharpTriple.columnTotalRatio,SharpTriple.columnAbsRatio]
  nlinarith only [h0,h1,h2]

theorem SharpTriple.floor_rows_common_order {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i) :
    (∑ i,Y.floorPowerRows i 0) ≤ ∑ i,(Y.floorPowerRows i 1+Y.floorPowerRows i 2+Y.floorPowerRows i 3) := by
  have h := Y.ddd_interpolation_correction_pos hp hw hD
  simp only [Fin.sum_univ_three] at h ⊢
  dsimp only [SharpTriple.floorPowerRows,SharpTriple.dddPowerRows]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  linarith only [h]

theorem SharpTriple.floor_rows_unit_bonus {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (j : Fin 4) : 1 ≤ ∑ i,Y.floorPowerRows i j^(1+1/(p-1)) := by
  have hs : p-1 ≠ 0 := by linarith only [two_lt_criticalExponent,hp]
  have he : 1+1/(p-1)=p/(p-1) := by field_simp [hs];ring
  rw [he]
  exact Y.ddd_plain_row_bonus hp hw hD j

/-- A simultaneous row/column reindex uses the SAME actual ratios, not a changed profile. -/
theorem SharpTriple.floor_rows_column_identity {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    dddFloorColumnArgs Y.floorPowerRows i=Y.dddColumnArguments i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [dddFloorColumnArgs,SharpTriple.floorPowerRows,SharpTriple.dddPowerRows,
      SharpTriple.dddColumnArguments,projectionNext,projectionPrev]

end HlawkaSchatten.AboveExponent
