/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSamePositive
/-! # Original Q4 exact actual sign reversal and negative same-sign exclusion -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- This is the already-proved signed-coordinate isometry, with all actual own norms retained. -/
theorem separation_exists_negated_units {p : ℝ} (X : SharpTriple p) :
    ∃ Y : SharpTriple p,
      (∀ i m, Y.inputs i m = -X.inputs i m) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ i m, Y.pairUnit i m = -X.pairUnit i m) ∧
      ∀ m, stationarityTotal Y.inputs m = -stationarityTotal X.inputs m := by
  obtain ⟨Y, hI, hN, hP, hW⟩ :=
    X.exists_oriented (Equiv.refl (Fin 3)) (fun _ => (-1 : ℝ)) (fun _ => by norm_num)
  have hi (i m : Fin 3) : Y.inputs i m = -X.inputs i m := by
    have h := congrFun (hI i) m
    simpa only [orient, Equiv.refl_apply, neg_one_mul] using h
  have hw (m : Fin 3) : stationarityTotal Y.inputs m = -stationarityTotal X.inputs m := by
    have h := congrFun hW m
    simpa only [orient, Equiv.refl_apply, neg_one_mul] using h
  have hb (i m : Fin 3) : Y.pairUnit i m = -X.pairUnit i m := by
    unfold SharpTriple.pairUnit
    rw [hP i]
    change (stationarityTotal Y.inputs m - Y.inputs i m) / lpNorm p (stationarityPair X.inputs i) =
      -((stationarityTotal X.inputs m - X.inputs i m) / lpNorm p (stationarityPair X.inputs i))
    rw [hw, hi]
    ring
  exact ⟨Y, hi, hN, hP, hb, hw⟩

/-- The full original negative same-sign branch is reduced by an actual isometry, never a free sign premise. -/
theorem separation_same_negative_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hminus : X.pairUnit (projectionNext k) m ≤ -(69 / 100 : ℝ))
    (hother : X.pairUnit (projectionPrev k) m ≤ -(69 / 100 : ℝ))
    (hhead : (3 : ℝ) ^ (-(1 / p)) ≤
      max (-X.pairUnit (projectionNext k) m) (-X.pairUnit (projectionPrev k) m)) : False := by
  obtain ⟨Y, hi, hn, hP, hB, hW⟩ := separation_exists_negated_units X
  apply separation_same_positive_impossible hp Y k m
  · rw [hB]
    linarith only [hminus]
  · rw [hB]
    linarith only [hother]
  · simpa only [hB] using hhead

end HlawkaSchatten.AboveExponent.UpperRay
