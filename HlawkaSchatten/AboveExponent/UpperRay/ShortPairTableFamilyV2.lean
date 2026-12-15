module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairChord
public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairTableSegments
public import Mathlib.Tactic.FinCases

/-! Literal original four-segment short-pair family; duplicated .74 endpoint keeps both authored rows. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def shortPairTableP0 (j : Fin 4) : ℝ := ![57/100, 37/50, 21/25, 91/100] j
noncomputable def shortPairTableP1 (j : Fin 4) : ℝ := ![37/50, 21/25, 91/100, 49/50] j
noncomputable def shortPairTableD0 (j : Fin 4) : ℝ := ![159/500, 517/1000, 277/500, 591/1000] j
noncomputable def shortPairTableD1 (j : Fin 4) : ℝ := ![463/1000, 277/500, 591/1000, 319/500] j
noncomputable def shortPairTableU0 (j : Fin 4) : ℝ := ![383/500, 147/200, 721/1000, 703/1000] j
noncomputable def shortPairTableU1 (j : Fin 4) : ℝ := ![749/1000, 721/1000, 703/1000, 67/100] j
noncomputable def shortPairTableR0 (j : Fin 4) : ℝ := ![1/2, 151/250, 161/250, 667/1000] j
noncomputable def shortPairTableR1 (j : Fin 4) : ℝ := ![3/5, 161/250, 667/1000, 693/1000] j
noncomputable def shortPairTableP (j : Fin 4) (t : ℝ) : ℝ := shortPairTableP0 j + (shortPairTableP1 j - shortPairTableP0 j) * t
noncomputable def shortPairTableD (j : Fin 4) (t : ℝ) : ℝ := shortPairTableD0 j + (shortPairTableD1 j - shortPairTableD0 j) * t
noncomputable def shortPairTableU (j : Fin 4) (t : ℝ) : ℝ := shortPairTableU0 j + (shortPairTableU1 j - shortPairTableU0 j) * t
noncomputable def shortPairTableR (j : Fin 4) (t : ℝ) : ℝ := shortPairTableR0 j + (shortPairTableR1 j - shortPairTableR0 j) * t

theorem short_pair_table_budget (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairBudget (shortPairTableR j t) < (196 / 1000 : ℝ) * shortPairTableP j t := by
  fin_cases j
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_budget_segment_01 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_budget_segment_23 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_budget_segment_34 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_budget_segment_45 ht

theorem short_pair_table_unit (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairTableU j t ^ (17 / 4 : ℝ) + shortPairTableD j t ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  fin_cases j
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_unit_segment_01 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_unit_segment_23 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_unit_segment_34 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_unit_segment_45 ht

theorem short_pair_table_secant (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < shortPairTableR j t * shortPairTableP j t + ((7 / 5 : ℝ) - shortPairTableP j t) / (87 / 100 : ℝ) * shortPairTableU j t - 1 := by
  fin_cases j
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_secant_segment_01 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_secant_segment_23 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_secant_segment_34 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableU, shortPairTableR, shortPairTableP0, shortPairTableP1, shortPairTableD0, shortPairTableD1, shortPairTableU0, shortPairTableU1, shortPairTableR0, shortPairTableR1] using original_short_secant_segment_45 ht

theorem affine_interval_bounds {l u x0 x1 t : ℝ} (hx0 : x0 ∈ Icc l u) (hx1 : x1 ∈ Icc l u)
    (ht : t ∈ Icc (0 : ℝ) 1) : x0 + (x1 - x0) * t ∈ Icc l u := by
  have h0 := mul_le_mul_of_nonneg_left hx0.1 (sub_nonneg.mpr ht.2)
  have h1 := mul_le_mul_of_nonneg_left hx1.1 ht.1
  have h2 := mul_le_mul_of_nonneg_left hx0.2 (sub_nonneg.mpr ht.2)
  have h3 := mul_le_mul_of_nonneg_left hx1.2 ht.1
  constructor <;> nlinarith only [h0, h1, h2, h3]

theorem short_pair_table_ranges (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairTableP j t ∈ Icc (57 / 100 : ℝ) (98 / 100 : ℝ) ∧
    shortPairTableD j t ∈ Icc (318 / 1000 : ℝ) (638 / 1000 : ℝ) ∧
    shortPairTableU j t ∈ Icc (670 / 1000 : ℝ) (766 / 1000 : ℝ) ∧
    shortPairTableR j t ∈ Icc (1 / 2 : ℝ) (693 / 1000 : ℝ) := by
  have hP0 : shortPairTableP0 j ∈ Icc (57 / 100 : ℝ) (98 / 100 : ℝ) := by fin_cases j <;> norm_num [shortPairTableP0]
  have hP1 : shortPairTableP1 j ∈ Icc (57 / 100 : ℝ) (98 / 100 : ℝ) := by fin_cases j <;> norm_num [shortPairTableP1]
  have hD0 : shortPairTableD0 j ∈ Icc (318 / 1000 : ℝ) (638 / 1000 : ℝ) := by fin_cases j <;> norm_num [shortPairTableD0]
  have hD1 : shortPairTableD1 j ∈ Icc (318 / 1000 : ℝ) (638 / 1000 : ℝ) := by fin_cases j <;> norm_num [shortPairTableD1]
  have hU0 : shortPairTableU0 j ∈ Icc (670 / 1000 : ℝ) (766 / 1000 : ℝ) := by fin_cases j <;> norm_num [shortPairTableU0]
  have hU1 : shortPairTableU1 j ∈ Icc (670 / 1000 : ℝ) (766 / 1000 : ℝ) := by fin_cases j <;> norm_num [shortPairTableU1]
  have hR0 : shortPairTableR0 j ∈ Icc (1 / 2 : ℝ) (693 / 1000 : ℝ) := by fin_cases j <;> norm_num [shortPairTableR0]
  have hR1 : shortPairTableR1 j ∈ Icc (1 / 2 : ℝ) (693 / 1000 : ℝ) := by fin_cases j <;> norm_num [shortPairTableR1]
  exact ⟨affine_interval_bounds hP0 hP1 ht, affine_interval_bounds hD0 hD1 ht,
    affine_interval_bounds hU0 hU1 ht, affine_interval_bounds hR0 hR1 ht⟩

theorem short_pair_table_closed_cover {P : ℝ} (hP : P ∈ Icc (57 / 100 : ℝ) (98 / 100 : ℝ)) :
    ∃ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ P = shortPairTableP j t := by
  by_cases h1 : P ≤ (74 / 100 : ℝ)
  · refine ⟨0, (P - 57 / 100) / ((74 / 100 : ℝ) - 57 / 100), ?_, ?_⟩
    · constructor <;> norm_num <;> linarith only [hP.1, h1]
    · norm_num [shortPairTableP, shortPairTableP0, shortPairTableP1]
      ring
  · by_cases h2 : P ≤ (84 / 100 : ℝ)
    · refine ⟨1, (P - 74 / 100) / ((84 / 100 : ℝ) - 74 / 100), ?_, ?_⟩
      · constructor <;> norm_num <;> linarith only [h1, h2]
      · norm_num [shortPairTableP, shortPairTableP0, shortPairTableP1]
        ring
    · by_cases h3 : P ≤ (91 / 100 : ℝ)
      · refine ⟨2, (P - 84 / 100) / ((91 / 100 : ℝ) - 84 / 100), ?_, ?_⟩
        · constructor <;> norm_num <;> linarith only [h2, h3]
        · norm_num [shortPairTableP, shortPairTableP0, shortPairTableP1]
          ring
      · refine ⟨3, (P - 91 / 100) / ((98 / 100 : ℝ) - 91 / 100), ?_, ?_⟩
        · constructor <;> norm_num <;> linarith only [h3, hP.2]
        · norm_num [shortPairTableP, shortPairTableP0, shortPairTableP1]
          ring

end HlawkaSchatten.AboveExponent.UpperRay
