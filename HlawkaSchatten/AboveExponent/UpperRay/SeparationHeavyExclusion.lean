/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeOrdered
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameNegative
/-! # Original Q4 exclusion of two heavy pairs, with all actual sign and order branches -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_opposite_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hminus : X.pairUnit (projectionPrev k) m ≤ -(69 / 100 : ℝ)) : False := by
  by_cases horder : -X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m
  · exact separation_opposite_ordered_impossible hp X k m hplus hminus horder
  · have hrev : X.pairUnit (projectionNext k) m ≤ -X.pairUnit (projectionPrev k) m :=
      le_of_not_ge horder
    obtain ⟨Y, hi, hn, hP, hB, hW⟩ := separation_exists_negated_units X
    let e : Equiv.Perm (Fin 3) := Equiv.swap (projectionNext k) (projectionPrev k)
    have heN : e (projectionNext k) = projectionPrev k := by fin_cases k <;> decide
    have heP : e (projectionPrev k) = projectionNext k := by fin_cases k <;> decide
    have heM : e (e m) = m := by fin_cases k <;> fin_cases m <;> decide
    obtain ⟨Z, hzI, hzN, hzP, hzB, hzW, hzD, hzT⟩ := Y.exists_reindexed e
    have hZn : Z.pairUnit (projectionNext k) (e m) = -X.pairUnit (projectionPrev k) m := by
      simpa only [heN, heM, hB] using hzB (projectionNext k) (e m)
    have hZp : Z.pairUnit (projectionPrev k) (e m) = -X.pairUnit (projectionNext k) m := by
      simpa only [heP, heM, hB] using hzB (projectionPrev k) (e m)
    apply separation_opposite_ordered_impossible hp Z k (e m)
    · rw [hZn]
      linarith only [hminus]
    · rw [hZp]
      linarith only [hplus]
    · rw [hZn, hZp]
      simpa only [neg_neg] using hrev

/-- Original heavy-separation statement, with the actual absolute head and all signs retained. -/
theorem separation_two_heavy_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hN : (69 / 100 : ℝ) ≤ |X.pairUnit (projectionNext k) m|)
    (hP : (69 / 100 : ℝ) ≤ |X.pairUnit (projectionPrev k) m|)
    (hhead : (3 : ℝ) ^ (-(1 / p)) ≤
      max |X.pairUnit (projectionNext k) m| |X.pairUnit (projectionPrev k) m|) : False := by
  by_cases hn : 0 ≤ X.pairUnit (projectionNext k) m
  · rw [abs_of_nonneg hn] at hN
    by_cases hj : 0 ≤ X.pairUnit (projectionPrev k) m
    · rw [abs_of_nonneg hj] at hP
      exact separation_same_positive_impossible hp X k m hN hP
        (by simpa only [abs_of_nonneg hn, abs_of_nonneg hj] using hhead)
    · have hj0 : X.pairUnit (projectionPrev k) m ≤ 0 := (lt_of_not_ge hj).le
      rw [abs_of_nonpos hj0] at hP
      exact separation_opposite_impossible hp X k m hN (by linarith only [hP])
  · have hn0 : X.pairUnit (projectionNext k) m ≤ 0 := (lt_of_not_ge hn).le
    rw [abs_of_nonpos hn0] at hN
    by_cases hj : X.pairUnit (projectionPrev k) m ≤ 0
    · rw [abs_of_nonpos hj] at hP
      exact separation_same_negative_impossible hp X k m
        (by linarith only [hN]) (by linarith only [hP])
        (by simpa only [abs_of_nonpos hn0, abs_of_nonpos hj] using hhead)
    · have hj0 : 0 ≤ X.pairUnit (projectionPrev k) m := (lt_of_not_ge hj).le
      rw [abs_of_nonneg hj0] at hP
      obtain ⟨Y, hi, hn, hpairs, hB, hW⟩ := separation_exists_negated_units X
      apply separation_opposite_impossible hp Y k m
      · rw [hB]
        exact hN
      · rw [hB]
        linarith only [hP]

end HlawkaSchatten.AboveExponent.UpperRay
