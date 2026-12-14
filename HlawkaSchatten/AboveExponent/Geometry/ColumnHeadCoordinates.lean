/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.DColumnLowCaps
public import HlawkaSchatten.AboveExponent.Geometry.TColumnRatios

/-!
# Actual signed column coordinates at the original pair head

The absolute input ratios, total ratio and own pair length all refer to
one sharp triple. The T diagonal retains its negative angular sign.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.columnAbsRatio {p : ℝ} (Y : SharpTriple p)
    (i m j : Fin 3) : ℝ := |Y.inputUnit j m| / Y.pairUnit i m

noncomputable def SharpTriple.columnTotalRatio {p : ℝ} (Y : SharpTriple p)
    (i m : Fin 3) : ℝ := stationarityTotal Y.inputs m / Y.pairUnit i m

/-- The actual D and T columns have the same closed input-ratio domains. -/
theorem SharpTriple.column_head_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (isT : Bool)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hkind : if isT then Y.IsTColumn i m else Y.IsDColumn i m)
    (hhead : isT = true → stationarityTotal Y.inputs m < Y.pairUnit i m) :
    0 < Y.pairUnit i m ∧ 0 ≤ Y.columnTotalRatio i m ∧
      (∀ j, Y.columnAbsRatio i m j ∈ Set.Icc (0 : ℝ) 1) ∧
      (isT = true → Y.columnTotalRatio i m ≤ 1 ∧
        ∀ j, Y.columnAbsRatio i m i ≤ Y.columnAbsRatio i m j) := by
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte] at hkind
    have hd := (Y.d_column_dominance hp i m hw hkind).1
    refine ⟨hd, div_nonneg hw.le hd.le, ?_, ?_⟩
    · intro j
      have h := Y.d_column_input_ratio_domains hp i m hw hkind j
      exact ⟨h.1, h.2.le⟩
    · simp
  · simp only [↓reduceIte] at hkind
    have hd := hw.trans (hhead rfl)
    have ht := Y.t_column_ratio_domains hp i m hw hkind (hhead rfl)
    have he (j : Fin 3) : |Y.inputUnit j m| = Y.inputUnit j m :=
      abs_of_pos (div_pos (hkind.1 j) (Y.input_pos j))
    refine ⟨hd, div_nonneg hw.le hd.le, ?_, ?_⟩
    · intro j
      simpa only [SharpTriple.columnAbsRatio, he] using ⟨(ht.2.1 j).1.le, (ht.2.1 j).2⟩
    · intro _
      refine ⟨ht.1.2.le, ?_⟩
      intro j
      simpa only [SharpTriple.columnAbsRatio, he] using ht.2.2.1 j

/-- Dividing the original angular budget retains exactly one negative T diagonal. -/
theorem SharpTriple.column_head_angular {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (isT : Bool)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hkind : if isT then Y.IsTColumn i m else Y.IsDColumn i m)
    (hhead : isT = true → stationarityTotal Y.inputs m < Y.pairUnit i m) :
    let k := sharpReciprocal p / (2 - sharpReciprocal p)
    k * Y.columnTotalRatio i m ^ (p - 1) +
      (∑ j, Y.columnAbsRatio i m j ^ (p - 1)) -
        (if isT then 2 * Y.columnAbsRatio i m i ^ (p - 1) else 0) = 1 + k := by
  have hA : 2 - sharpReciprocal p ≠ 0 := by
    have hl := (sharpReciprocal_pos_and_lt_one hp).2
    linarith only [hl]
  dsimp only
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hkind ⊢
    have hh := Y.d_column_angular_budget hp i m hw hkind
    change sharpReciprocal p * Y.columnTotalRatio i m ^ (p - 1) +
      (2 - sharpReciprocal p) * (∑ j, Y.columnAbsRatio i m j ^ (p - 1)) = 2 at hh
    field_simp [hA]
    nlinarith only [hh]
  · simp only [↓reduceIte] at hkind ⊢
    have hh := Y.t_column_angular_budget hp i m hw hkind (hhead rfl)
    have he (j : Fin 3) : |Y.inputUnit j m| = Y.inputUnit j m :=
      abs_of_pos (div_pos (hkind.1 j) (Y.input_pos j))
    simp only [SharpTriple.columnAbsRatio, he, SharpTriple.columnTotalRatio]
    field_simp [hA]
    nlinarith only [hh]

/-- Both original pair-length expressions use these same absolute column coordinates. -/
theorem SharpTriple.column_head_lengths {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (isT : Bool)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hkind : if isT then Y.IsTColumn i m else Y.IsDColumn i m)
    (hhead : isT = true → stationarityTotal Y.inputs m < Y.pairUnit i m) :
    lpNorm p (stationarityPair Y.inputs i) = Y.columnTotalRatio i m +
        (if isT then -1 else 1) * lpNorm p (Y.inputs i) * Y.columnAbsRatio i m i ∧
      lpNorm p (stationarityPair Y.inputs i) =
        lpNorm p (Y.inputs (projectionNext i)) * Y.columnAbsRatio i m (projectionNext i) +
        lpNorm p (Y.inputs (projectionPrev i)) * Y.columnAbsRatio i m (projectionPrev i) := by
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hkind ⊢
    exact Y.d_column_length_equations hp i m hw hkind
  · simp only [↓reduceIte, neg_one_mul] at hkind ⊢
    have hh := Y.t_column_length_equations i m hkind (hw.trans (hhead rfl))
    have he (j : Fin 3) : |Y.inputUnit j m| = Y.inputUnit j m :=
      abs_of_pos (div_pos (hkind.1 j) (Y.input_pos j))
    simpa only [SharpTriple.columnAbsRatio, SharpTriple.columnTotalRatio, he,
      sub_eq_add_neg, neg_mul] using hh

end HlawkaSchatten.AboveExponent
