/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.AlignedLabels
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationUnitCoordinates
/-! # Original Q4 compatible positive-total and dominant-head orientation from paid generic geometry -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The actual selected D or T pair is positive and dominates EVERY signed pair magnitude. -/
theorem separation_column_head_dominates {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal X.inputs m)
    (hlabel : X.HasColumnLabel i m) :
    0 < X.pairUnit i m ∧ ∀ j : Fin 3, |X.pairUnit j m| ≤ X.pairUnit i m := by
  rcases hlabel with hD | hT
  · have hd := X.d_column_dominance hp i m hw hD
    refine ⟨hd.1, ?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      rw [abs_of_pos hd.1]
    · exact (hd.2.2.2 j hji).le
  · have hb (j : Fin 3) : 0 < X.pairUnit j m := by
      have he : stationarityPair X.inputs j m =
          X.inputs (projectionNext j) m + X.inputs (projectionPrev j) m := by
        fin_cases j <;> simp [stationarityPair, stationarityTotal, Fin.sum_univ_three,
          projectionNext, projectionPrev] <;> ring
      unfold SharpTriple.pairUnit
      apply div_pos _ (X.pair_pos j)
      rw [he]
      exact add_pos (hT.1 _) (hT.1 _)
    refine ⟨hb i, ?_⟩
    intro j
    rw [abs_of_pos (hb j)]
    exact hT.2 j

/-- Exact generic signed coordinate transport supplies compatible positive totals and dominant diagonal pairs. -/
theorem separation_exists_aligned_dominant {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.HasColumnLabel m m) ∧
      (∀ m, 0 < Y.pairUnit m m) ∧
      ∀ i m, |Y.pairUnit i m| ≤ Y.pairUnit m m := by
  obtain ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, ht⟩ :=
    X.exists_aligned_column_labels (upper_ray_above_critical hp)
  have hd (m : Fin 3) := separation_column_head_dominates (upper_ray_above_critical hp) Y m m (hw m) (hl m)
  exact ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, (fun m => (hd m).1), (fun i m => (hd m).2 i)⟩

end HlawkaSchatten.AboveExponent.UpperRay
