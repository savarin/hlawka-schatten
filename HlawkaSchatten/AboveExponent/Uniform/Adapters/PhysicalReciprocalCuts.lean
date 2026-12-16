/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Adapters.RowReciprocalClose
public import HlawkaSchatten.AboveExponent.Uniform.Adapters.LargeAExponentCoordinate

/-! The three original closed physical cuts follow from two overlapping uniform rows. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem uniform_first_cut_reciprocal_lower_of_physical_bounds {p : ℝ}
    (hpC : criticalExponent < p) (hpTop : p ≤ (16 / 5 : ℝ)) (X : SharpTriple p)
    (hN : ∀ i, (19 / 50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m / lpNorm p (stationarityPair X.inputs i))) ≤ 17 / 25) :
    1 / cyclicConstant p ≤ sharpReciprocal p := by
  by_cases hp3 : p ≤ 3
  · have hcoord := lower_exponent_coordinate
      (show p ∈ Icc (5419 / 2000 : ℝ) 3 from ⟨(uniform_actual_exponent_lower hpC).1.le, hp3⟩)
    obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ analysisValue Rows.loP s = p :=
      ⟨lowerExponentCoordinate p, hcoord.1, hcoord.2⟩
    subst p
    exact lower_row_reciprocal_lower hs hpC X hN hdiag hother hW hhead hTV
  · have hcoord := upper_exponent_coordinate
      (show p ∈ Icc (3 : ℝ) (17 / 4) from ⟨(lt_of_not_ge hp3).le, by linarith only [hpTop]⟩)
    obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ analysisValue Rows.upP s = p :=
      ⟨upperExponentCoordinate p, hcoord.1, hcoord.2⟩
    subst p
    exact upper_row_reciprocal_lower hs hpC X hN hdiag hother hW hhead hTV

theorem uniform_middle_cut_reciprocal_lower_of_physical_bounds {p : ℝ}
    (hpC : criticalExponent < p) (hpLo : (16 / 5 : ℝ) ≤ p) (hpTop : p ≤ (17 / 5 : ℝ))
    (X : SharpTriple p)
    (hN : ∀ i, (19 / 50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m / lpNorm p (stationarityPair X.inputs i))) ≤ 17 / 25) :
    1 / cyclicConstant p ≤ sharpReciprocal p := by
  have hcoord := upper_exponent_coordinate
    (show p ∈ Icc (3 : ℝ) (17 / 4) from
      ⟨by linarith only [hpLo], by linarith only [hpTop]⟩)
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ analysisValue Rows.upP s = p :=
    ⟨upperExponentCoordinate p, hcoord.1, hcoord.2⟩
  subst p
  exact upper_row_reciprocal_lower hs hpC X hN hdiag hother hW hhead hTV

theorem uniform_upper_cut_reciprocal_lower_of_physical_bounds {p : ℝ}
    (hpC : criticalExponent < p) (hpLo : (17 / 5 : ℝ) ≤ p) (hpTop : p ≤ (17 / 4 : ℝ))
    (X : SharpTriple p)
    (hN : ∀ i, (19 / 50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m / lpNorm p (stationarityPair X.inputs i))) ≤ 7 / 10) :
    1 / cyclicConstant p ≤ sharpReciprocal p := by
  have hcoord := upper_largeA_exponent_coordinate (show p ∈ Icc (17 / 5 : ℝ) (17 / 4) from ⟨hpLo, hpTop⟩)
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, s ∈ Icc (8 / 25 : ℝ) 1 ∧ analysisValue Rows.upP s = p :=
    ⟨upperExponentCoordinate p, hcoord.1, hcoord.2⟩
  subst p
  exact upper_row_reciprocal_lower_at_seventy ⟨by linarith only [hs.1], hs.2⟩ hs.1 hpC X
    hN hdiag hother hW hhead hTV

end HlawkaSchatten.AboveExponent.Uniform
