/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnLabelBijection

/-!
# Actual sharp data with aligned column labels

Only coordinate columns are permuted. The input indices, actual input
and pair lengths, total normalization and sharp cost are retained.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Positive total orientation and the derived label bijection align the actual columns. -/
theorem SharpTriple.exists_aligned_column_labels {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.HasColumnLabel m m) ∧
      ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m := by
  classical
  obtain ⟨s, Z, hs, hZi, hZn, hZb, hZt, hZw⟩ := X.exists_positive_total_orientation hp
  obtain ⟨label, hlabel⟩ := Z.exists_column_labels hp hZw
  have hvalid (m : Fin 3) : Z.HasColumnLabel (label m) m := (hlabel m).1
  have hbij := (Z.column_labels_bijective_and_t_head hp hZw label hvalid).1
  let e0 : Equiv.Perm (Fin 3) := Equiv.ofBijective label hbij
  let e : Equiv.Perm (Fin 3) := e0.symm
  have he (m : Fin 3) : label (e m) = m := e0.apply_symm_apply m
  obtain ⟨Y, hYi, hYn, hYb, hYt⟩ :=
    Z.exists_oriented e (fun _ => 1) (fun _ => by norm_num)
  have hinput (i m : Fin 3) : Y.inputs i m = Z.inputs i (e m) := by
    rw [hYi i]
    exact one_mul _
  have htotal (m : Fin 3) : stationarityTotal Y.inputs m =
      stationarityTotal Z.inputs (e m) := by
    rw [hYt]
    exact one_mul _
  have hpair (i m : Fin 3) : Y.pairUnit i m = Z.pairUnit i (e m) := by
    unfold SharpTriple.pairUnit
    rw [hYb i]
    change (stationarityTotal Y.inputs m - Y.inputs i m) /
        lpNorm p (stationarityPair Z.inputs i) =
      (stationarityTotal Z.inputs (e m) - Z.inputs i (e m)) /
        lpNorm p (stationarityPair Z.inputs i)
    rw [htotal m, hinput i m]
  have hrel (i m : Fin 3) : Y.HasColumnLabel i m ↔ Z.HasColumnLabel i (e m) := by
    simp only [SharpTriple.HasColumnLabel, SharpTriple.IsDColumn, SharpTriple.IsTColumn,
      hinput, hpair]
  have hw (m : Fin 3) : 0 < stationarityTotal Y.inputs m := by
    rw [htotal m]
    exact hZw (e m)
  have haligned (m : Fin 3) : Y.HasColumnLabel m m := by
    apply (hrel m m).mpr
    have h := hvalid (e m)
    rw [he m] at h
    exact h
  refine ⟨e, (fun m => s (e m)), Y, (fun m => hs (e m)), ?_, ?_, ?_, ?_, hw, haligned, ?_⟩
  · intro i m
    rw [hinput i m, hZi i (e m)]
  · intro i
    exact (hYn i).trans (hZn i)
  · intro i
    exact (hYb i).trans (hZb i)
  · intro m
    rw [htotal m, hZt (e m)]
  · exact (Y.column_labels_bijective_and_t_head hp hw (fun m => m) haligned).2

end HlawkaSchatten.AboveExponent
