/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Original low MAIN closed boxes

The literal original 21 boxes cover all three unit lengths with only
the two D lengths ordered, including every shared projection boundary.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Geometry

structure MainLowBox where
  tag : ℕ
  alo : ℚ
  ahi : ℚ
  blo : ℚ
  bhi : ℚ
  mlo : ℚ
  mhi : ℚ

def MainLowBox.Contains (B : MainLowBox) (a b m rho : ℝ) : Prop :=
  (B.alo : ℝ) ≤ a ∧ a ≤ (B.ahi : ℝ) ∧ (B.blo : ℝ) ≤ b ∧ b ≤ (B.bhi : ℝ) ∧
    (B.mlo : ℝ) ≤ m ∧ m ≤ (B.mhi : ℝ) ∧
    (if B.tag = 0 then 0 ≤ rho ∧ rho ≤ 1 / 9 else
      if B.tag = 1 then 1 / 9 ≤ rho ∧ rho ≤ 1 else 0 ≤ rho ∧ rho ≤ 1)

def mainLowBoxes : Fin 21 → MainLowBox :=
  ![⟨0, (0 / 1), (16 / 25), (0 / 1), (16 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (16 / 25), (21 / 25), (0 / 1), (19 / 50), (0 / 1), (23 / 50)⟩,
    ⟨0, (16 / 25), (21 / 25), (19 / 50), (16 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (16 / 25), (21 / 25), (16 / 25), (21 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (0 / 1), (6 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (6 / 25), (12 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (12 / 25), (18 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (18 / 25), (1 / 1), (0 / 1), (23 / 50)⟩,
    ⟨1, (0 / 1), (3 / 5), (0 / 1), (3 / 5), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (0 / 1), (6 / 25), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (6 / 25), (43 / 100), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (43 / 100), (63 / 100), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (63 / 100), (1 / 1), (0 / 1), (23 / 50)⟩,
    ⟨2, (0 / 1), (2 / 5), (0 / 1), (2 / 5), (23 / 50), (18 / 25)⟩,
    ⟨2, (0 / 1), (2 / 5), (0 / 1), (2 / 5), (18 / 25), (1 / 1)⟩,
    ⟨2, (2 / 5), (13 / 20), (0 / 1), (8 / 25), (23 / 50), (18 / 25)⟩,
    ⟨2, (2 / 5), (13 / 20), (0 / 1), (8 / 25), (18 / 25), (1 / 1)⟩,
    ⟨2, (2 / 5), (13 / 20), (8 / 25), (13 / 20), (23 / 50), (1 / 1)⟩,
    ⟨2, (13 / 20), (1 / 1), (0 / 1), (23 / 100), (23 / 50), (1 / 1)⟩,
    ⟨2, (13 / 20), (1 / 1), (23 / 100), (13 / 25), (23 / 50), (1 / 1)⟩,
    ⟨2, (13 / 20), (1 / 1), (13 / 25), (1 / 1), (23 / 50), (1 / 1)⟩]

/-- The original closed length boxes and their original projection tags cover the whole ordered domain. -/
theorem main_low_boxes_cover {a b m rho : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (hba : b ≤ a) :
    ∃ i : Fin 21, (mainLowBoxes i).Contains a b m rho := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  rcases hm with ⟨hm0, hm1⟩
  rcases hrho with ⟨hr0, hr1⟩
  by_cases h20 : m ≤ (23 / 50 : ℝ)
  · by_cases h19 : rho ≤ (1 / 9 : ℝ)
    · by_cases h7 : a ≤ (16 / 25 : ℝ)
      · refine ⟨(0 : Fin 21), ?_⟩
        norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · by_cases h6 : a ≤ (21 / 25 : ℝ)
        · by_cases h2 : b ≤ (19 / 50 : ℝ)
          · refine ⟨(1 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · by_cases h1 : b ≤ (16 / 25 : ℝ)
            · refine ⟨(2 : Fin 21), ?_⟩
              norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
            · refine ⟨(3 : Fin 21), ?_⟩
              norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · by_cases h5 : b ≤ (6 / 25 : ℝ)
          · refine ⟨(4 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · by_cases h4 : b ≤ (12 / 25 : ℝ)
            · refine ⟨(5 : Fin 21), ?_⟩
              norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
            · by_cases h3 : b ≤ (18 / 25 : ℝ)
              · refine ⟨(6 : Fin 21), ?_⟩
                norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
              · refine ⟨(7 : Fin 21), ?_⟩
                norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
    · by_cases h11 : a ≤ (3 / 5 : ℝ)
      · refine ⟨(8 : Fin 21), ?_⟩
        norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · by_cases h10 : b ≤ (6 / 25 : ℝ)
        · refine ⟨(9 : Fin 21), ?_⟩
          norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · by_cases h9 : b ≤ (43 / 100 : ℝ)
          · refine ⟨(10 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · by_cases h8 : b ≤ (63 / 100 : ℝ)
            · refine ⟨(11 : Fin 21), ?_⟩
              norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
            · refine ⟨(12 : Fin 21), ?_⟩
              norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
  · by_cases h18 : a ≤ (2 / 5 : ℝ)
    · by_cases h12 : m ≤ (18 / 25 : ℝ)
      · refine ⟨(13 : Fin 21), ?_⟩
        norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · refine ⟨(14 : Fin 21), ?_⟩
        norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
    · by_cases h17 : a ≤ (13 / 20 : ℝ)
      · by_cases h14 : b ≤ (8 / 25 : ℝ)
        · by_cases h13 : m ≤ (18 / 25 : ℝ)
          · refine ⟨(15 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · refine ⟨(16 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · refine ⟨(17 : Fin 21), ?_⟩
          norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · by_cases h16 : b ≤ (23 / 100 : ℝ)
        · refine ⟨(18 : Fin 21), ?_⟩
          norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · by_cases h15 : b ≤ (13 / 25 : ℝ)
          · refine ⟨(19 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · refine ⟨(20 : Fin 21), ?_⟩
            norm_num [mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith

end HlawkaSchatten.AboveExponent.Geometry
