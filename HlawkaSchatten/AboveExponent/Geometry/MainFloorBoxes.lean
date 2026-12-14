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

/-! # Original eight closed DDD floor boxes -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

structure MainFloorBox where
  a0 : ℚ
  a1 : ℚ
  b0 : ℚ
  b1 : ℚ

noncomputable def MainFloorBox.Contains (B : MainFloorBox) (a b m : ℝ) : Prop :=
  (B.a0:ℝ) ≤ a ∧ a ≤ (B.a1:ℝ) ∧ (B.b0:ℝ) ≤ b ∧ b ≤ (B.b1:ℝ) ∧ 0 ≤ m ∧ m ≤ 19/50

def mainFloorBoxes : Fin 8 → MainFloorBox :=
  ![⟨0,16/25,0,16/25⟩,⟨16/25,21/25,0,19/50⟩,⟨16/25,21/25,19/50,16/25⟩,
    ⟨16/25,21/25,16/25,21/25⟩,⟨21/25,1,0,6/25⟩,⟨21/25,1,6/25,12/25⟩,
    ⟨21/25,1,12/25,18/25⟩,⟨21/25,1,18/25,1⟩]

/-- Every original normalized ordered candidate for a failed absolute floor lies in one original closed box. -/
theorem main_floor_boxes_cover {a b m : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) (19/50)) (horder : b ≤ a) :
    ∃ c : Fin 8,(mainFloorBoxes c).Contains a b m := by
  by_cases h0 : a ≤ 16/25
  · refine ⟨0,?_⟩
    norm_num [mainFloorBoxes,MainFloorBox.Contains]
    exact ⟨ha.1,h0,hb.1,horder.trans h0,hm.1,hm.2⟩
  by_cases h1 : a ≤ 21/25
  · by_cases hb1 : b ≤ 19/50
    · refine ⟨1,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h0).le,h1,hb.1,hb1,hm.1,hm.2⟩
    by_cases hb2 : b ≤ 16/25
    · refine ⟨2,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h0).le,h1,(lt_of_not_ge hb1).le,hb2,hm.1,hm.2⟩
    · refine ⟨3,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h0).le,h1,(lt_of_not_ge hb2).le,horder.trans h1,hm.1,hm.2⟩
  · by_cases hb1 : b ≤ 6/25
    · refine ⟨4,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,hb.1,hb1,hm.1,hm.2⟩
    by_cases hb2 : b ≤ 12/25
    · refine ⟨5,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,(lt_of_not_ge hb1).le,hb2,hm.1,hm.2⟩
    by_cases hb3 : b ≤ 18/25
    · refine ⟨6,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,(lt_of_not_ge hb2).le,hb3,hm.1,hm.2⟩
    · refine ⟨7,?_⟩
      norm_num [mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,(lt_of_not_ge hb3).le,hb.2,hm.1,hm.2⟩

end HlawkaSchatten.AboveExponent
