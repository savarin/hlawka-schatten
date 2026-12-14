/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
/-! # The original six closed peak boxes, with only the first two lengths ordered -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

structure MainPeakBox where
  a0 : ℚ
  a1 : ℚ
  b0 : ℚ
  b1 : ℚ
  m0 : ℚ
  m1 : ℚ
noncomputable def MainPeakBox.Contains (B : MainPeakBox) (a b m : ℝ) : Prop :=
  (B.a0:ℝ) ≤ a ∧ a ≤ (B.a1:ℝ) ∧ (B.b0:ℝ) ≤ b ∧ b ≤ (B.b1:ℝ) ∧
    (B.m0:ℝ) ≤ m ∧ m ≤ (B.m1:ℝ)
def mainPeakBoxes : Fin 6 → MainPeakBox :=
  ![⟨19/50,7/10,19/50,7/10,19/50,3/5⟩,⟨19/50,7/10,19/50,7/10,3/5,1⟩,
    ⟨7/10,1,19/50,7/10,19/50,3/5⟩,⟨7/10,1,19/50,7/10,3/5,1⟩,
    ⟨7/10,1,7/10,1,19/50,3/5⟩,⟨7/10,1,7/10,1,3/5,1⟩]

/-- Every original peak-domain point is covered; the third length is NOT ordered with the first two. -/
theorem main_peak_boxes_cover {a b m : ℝ} (ha : a ∈ Set.Icc (19/50:ℝ) 1)
    (hb : b ∈ Set.Icc (19/50:ℝ) 1) (hm : m ∈ Set.Icc (19/50:ℝ) 1) (horder : b ≤ a) :
    ∃ c : Fin 6,(mainPeakBoxes c).Contains a b m := by
  by_cases h0 : a ≤ 7/10
  · by_cases hM : m ≤ 3/5
    · refine ⟨0,?_⟩
      norm_num [mainPeakBoxes,MainPeakBox.Contains]
      exact ⟨ha.1,h0,hb.1,horder.trans h0,hm.1,hM⟩
    · refine ⟨1,?_⟩
      norm_num [mainPeakBoxes,MainPeakBox.Contains]
      exact ⟨ha.1,h0,hb.1,horder.trans h0,(lt_of_not_ge hM).le,hm.2⟩
  · by_cases h1 : b ≤ 7/10
    · by_cases hM : m ≤ 3/5
      · refine ⟨2,?_⟩
        norm_num [mainPeakBoxes,MainPeakBox.Contains]
        exact ⟨(lt_of_not_ge h0).le,ha.2,hb.1,h1,hm.1,hM⟩
      · refine ⟨3,?_⟩
        norm_num [mainPeakBoxes,MainPeakBox.Contains]
        exact ⟨(lt_of_not_ge h0).le,ha.2,hb.1,h1,(lt_of_not_ge hM).le,hm.2⟩
    · by_cases hM : m ≤ 3/5
      · refine ⟨4,?_⟩
        norm_num [mainPeakBoxes,MainPeakBox.Contains]
        exact ⟨(lt_of_not_ge h0).le,ha.2,(lt_of_not_ge h1).le,hb.2,hm.1,hM⟩
      · refine ⟨5,?_⟩
        norm_num [mainPeakBoxes,MainPeakBox.Contains]
        exact ⟨(lt_of_not_ge h0).le,ha.2,(lt_of_not_ge h1).le,hb.2,(lt_of_not_ge hM).le,hm.2⟩

end HlawkaSchatten.AboveExponent
