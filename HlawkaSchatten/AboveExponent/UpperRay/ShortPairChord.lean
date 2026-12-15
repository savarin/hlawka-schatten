module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairBudgetConvexV2

/-! Original four CLOSED short-pair coefficient chords, with actual convexity and paid endpoints. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_pair_budget_chord_lt {P0 P1 R0 R1 t : ℝ}
    (hR0 : R0 ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ))
    (hR1 : R1 ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ))
    (h0 : shortPairBudget R0 < (196 / 1000 : ℝ) * P0)
    (h1 : shortPairBudget R1 < (196 / 1000 : ℝ) * P1) (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairBudget (R0 + (R1 - R0) * t) < (196 / 1000 : ℝ) * (P0 + (P1 - P0) * t) := by
  have h := short_pair_budget_convex.2 hR0 hR1
    (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = (1 : ℝ) by ring)
  simp only [smul_eq_mul] at h
  have heR : R0 + (R1 - R0) * t = (1 - t) * R0 + t * R1 := by ring
  rw [heR]
  by_cases ht1 : t = 1
  · simp only [ht1, sub_self, zero_mul, one_mul, zero_add]
    convert! h1 using 1 <;> ring
  · have ht' : t < 1 := lt_of_le_of_ne ht.2 ht1
    have h0' := mul_lt_mul_of_pos_left h0 (show 0 < 1 - t by linarith only [ht'])
    have h1' := mul_le_mul_of_nonneg_left h1.le ht.1
    nlinarith only [h, h0', h1']

theorem original_short_budget_segment_01 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairBudget ((1/2 : ℝ) + ((3/5 : ℝ) - (1/2 : ℝ)) * t) <
      (196 / 1000 : ℝ) * ((57/100 : ℝ) + ((37/50 : ℝ) - (57/100 : ℝ)) * t) := by
  exact short_pair_budget_chord_lt (by norm_num) (by norm_num)
    original_short_pair_endpoint_1.2 original_short_pair_endpoint_2.2 ht

theorem original_short_budget_segment_23 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairBudget ((151/250 : ℝ) + ((161/250 : ℝ) - (151/250 : ℝ)) * t) <
      (196 / 1000 : ℝ) * ((37/50 : ℝ) + ((21/25 : ℝ) - (37/50 : ℝ)) * t) := by
  exact short_pair_budget_chord_lt (by norm_num) (by norm_num)
    original_short_pair_endpoint_3.2 original_short_pair_endpoint_4.2 ht

theorem original_short_budget_segment_34 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairBudget ((161/250 : ℝ) + ((667/1000 : ℝ) - (161/250 : ℝ)) * t) <
      (196 / 1000 : ℝ) * ((21/25 : ℝ) + ((91/100 : ℝ) - (21/25 : ℝ)) * t) := by
  exact short_pair_budget_chord_lt (by norm_num) (by norm_num)
    original_short_pair_endpoint_4.2 original_short_pair_endpoint_5.2 ht

theorem original_short_budget_segment_45 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shortPairBudget ((667/1000 : ℝ) + ((693/1000 : ℝ) - (667/1000 : ℝ)) * t) <
      (196 / 1000 : ℝ) * ((91/100 : ℝ) + ((49/50 : ℝ) - (91/100 : ℝ)) * t) := by
  exact short_pair_budget_chord_lt (by norm_num) (by norm_num)
    original_short_pair_endpoint_5.2 original_short_pair_endpoint_6.2 ht

end HlawkaSchatten.AboveExponent.UpperRay
