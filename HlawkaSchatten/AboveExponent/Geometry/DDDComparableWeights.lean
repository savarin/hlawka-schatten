/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.DDDPeakAngular
/-! # Original pairwise multiplier comparison supplies the actual angular sign, including a zero minimum -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Select an actual minimum coefficient without permuting any input, head or angular row. -/
theorem three_comparable_minimum_exists (d : Fin 3 → ℝ) (hd : ∀ i,0 ≤ d i)
    (hcomp : ∀ i j,2*d i ≤ 3*d j) :
    ∃ r : ℝ,0 ≤ r ∧ (∀ i,r ≤ d i) ∧ (∀ i,d i ≤ (3/2)*r) := by
  by_cases h01 : d 0 ≤ d 1
  · by_cases h02 : d 0 ≤ d 2
    · refine ⟨d 0,hd 0,?_,?_⟩
      · intro i
        fin_cases i
        · exact le_rfl
        · exact h01
        · exact h02
      · intro i
        linarith only [hcomp i 0]
    · have h20 : d 2 ≤ d 0 := (lt_of_not_ge h02).le
      refine ⟨d 2,hd 2,?_,?_⟩
      · intro i
        fin_cases i
        · exact h20
        · exact h20.trans h01
        · exact le_rfl
      · intro i
        linarith only [hcomp i 2]
  · have h10 : d 1 ≤ d 0 := (lt_of_not_ge h01).le
    by_cases h12 : d 1 ≤ d 2
    · refine ⟨d 1,hd 1,?_,?_⟩
      · intro i
        fin_cases i
        · exact h10
        · exact le_rfl
        · exact h12
      · intro i
        linarith only [hcomp i 1]
    · have h21 : d 2 ≤ d 1 := (lt_of_not_ge h12).le
      refine ⟨d 2,hd 2,?_,?_⟩
      · intro i
        fin_cases i
        · exact h21.trans h10
        · exact h21
        · exact le_rfl
      · intro i
        linarith only [hcomp i 2]

/-- The SAME actual head vector and total row pay (P) from every original pairwise finite coefficient guard. -/
theorem SharpTriple.ddd_comparable_angular_nonneg_of_pairwise {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (d : Fin 3 → ℝ) (hd : ∀ i,0 ≤ d i) (hcomp : ∀ i j,2*d i ≤ 3*d j) :
    0 ≤ ∑ i,d i*(1-Y.dddPowerRows 0 i) := by
  obtain ⟨r,hr,hlo,hhi⟩ := three_comparable_minimum_exists d hd hcomp
  exact Y.ddd_comparable_angular_nonneg hp hw hD d hr hlo hhi

end HlawkaSchatten.AboveExponent
