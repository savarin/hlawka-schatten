/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameOrdered
public import HlawkaSchatten.AboveExponent.Geometry.SharpReindex
/-! # Actual same-positive separation with BOTH original pair orderings -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The exact already-proved sharp-data permutation discharges the second ordering; no exchange premise is used. -/
theorem separation_same_positive_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hother : (69 / 100 : ℝ) ≤ X.pairUnit (projectionPrev k) m)
    (hhead : (3 : ℝ) ^ (-(1 / p)) ≤
      max (X.pairUnit (projectionNext k) m) (X.pairUnit (projectionPrev k) m)) : False := by
  by_cases horder : X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m
  · have hh : (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit (projectionNext k) m := by
      simpa only [max_eq_left horder] using hhead
    exact separation_same_ordered_impossible hp X k m hplus hother horder hh
  · have hrev : X.pairUnit (projectionNext k) m ≤ X.pairUnit (projectionPrev k) m := le_of_not_ge horder
    have hh : (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit (projectionPrev k) m := by
      simpa only [max_eq_right hrev] using hhead
    let e : Equiv.Perm (Fin 3) := Equiv.swap (projectionNext k) (projectionPrev k)
    have heN : e (projectionNext k) = projectionPrev k := by fin_cases k <;> decide
    have heP : e (projectionPrev k) = projectionNext k := by fin_cases k <;> decide
    have heM : e (e m) = m := by fin_cases k <;> fin_cases m <;> decide
    obtain ⟨Y, hI, hN, hP, hB, hW, hD, hT⟩ := X.exists_reindexed e
    have hYn : Y.pairUnit (projectionNext k) (e m) = X.pairUnit (projectionPrev k) m := by
      simpa only [heN, heM] using hB (projectionNext k) (e m)
    have hYp : Y.pairUnit (projectionPrev k) (e m) = X.pairUnit (projectionNext k) m := by
      simpa only [heP, heM] using hB (projectionPrev k) (e m)
    exact separation_same_ordered_impossible hp Y k (e m)
      (by simpa only [hYn] using hother) (by simpa only [hYp] using hplus)
      (by simpa only [hYn, hYp] using hrev) (by simpa only [hYn] using hh)

end HlawkaSchatten.AboveExponent.UpperRay
