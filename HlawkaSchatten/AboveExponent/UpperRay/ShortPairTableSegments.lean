module

public import HlawkaSchatten.AboveExponent.UpperRay.PairFixedBudgetsV2
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Original four closed short-pair table segments: whole-polynomial secants and unit reserves. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_pair_affine_unit_reserve {U0 U1 D0 D1 : ℝ}
    (hU0 : 0 ≤ U0) (hU1 : 0 ≤ U1) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (h0 : U0 ^ (17 / 4 : ℝ) + D0 ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ))
    (h1 : U1 ^ (17 / 4 : ℝ) + D1 ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (U0 + (U1 - U0) * t) ^ (17 / 4 : ℝ) +
      (D0 + (D1 - D0) * t) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  have hU := (convexOn_rpow (p := (17 / 4 : ℝ)) (by norm_num)).2 hU0 hU1
    (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = (1 : ℝ) by ring)
  have hD := (convexOn_rpow (p := (17 / 4 : ℝ)) (by norm_num)).2 hD0 hD1
    (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = (1 : ℝ) by ring)
  simp only [smul_eq_mul] at hU hD
  have heU : U0 + (U1 - U0) * t = (1 - t) * U0 + t * U1 := by ring
  have heD : D0 + (D1 - D0) * t = (1 - t) * D0 + t * D1 := by ring
  rw [heU, heD]
  by_cases hOne : t = 1
  · simp only [hOne, sub_self, zero_mul, one_mul, zero_add]
    exact h1
  · have hlt : 0 < 1 - t := by
      have ht' : t < 1 := lt_of_le_of_ne ht.2 hOne
      linarith only [ht']
    have h0' := mul_lt_mul_of_pos_left h0 hlt
    have h1' := mul_le_mul_of_nonneg_left h1.le ht.1
    nlinarith only [hU, hD, h0', h1']

theorem original_short_secant_segment_01 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (57/100 : ℝ) + ((37/50 : ℝ) - (57/100 : ℝ)) * t
    let U := (383/500 : ℝ) + ((749/1000 : ℝ) - (383/500 : ℝ)) * t
    let R := (1/2 : ℝ) + ((3/5 : ℝ) - (1/2 : ℝ)) * t
    0 < R * P + ((7 / 5 : ℝ) - P) / (87 / 100 : ℝ) * U - 1 := by
  dsimp only
  have h0 := sq_nonneg t
  have h1 := sq_nonneg (1 - t)
  have h2 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith only [h0, h1, h2]

theorem original_short_unit_segment_01 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((383/500 : ℝ) + ((749/1000 : ℝ) - (383/500 : ℝ)) * t) ^ (17 / 4 : ℝ) + ((159/500 : ℝ) + ((463/1000 : ℝ) - (159/500 : ℝ)) * t) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  exact short_pair_affine_unit_reserve (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_unit_reserve_1 original_short_unit_reserve_2 ht

theorem original_short_secant_segment_23 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (37/50 : ℝ) + ((21/25 : ℝ) - (37/50 : ℝ)) * t
    let U := (147/200 : ℝ) + ((721/1000 : ℝ) - (147/200 : ℝ)) * t
    let R := (151/250 : ℝ) + ((161/250 : ℝ) - (151/250 : ℝ)) * t
    0 < R * P + ((7 / 5 : ℝ) - P) / (87 / 100 : ℝ) * U - 1 := by
  dsimp only
  have h0 := sq_nonneg t
  have h1 := sq_nonneg (1 - t)
  have h2 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith only [h0, h1, h2]

theorem original_short_unit_segment_23 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((147/200 : ℝ) + ((721/1000 : ℝ) - (147/200 : ℝ)) * t) ^ (17 / 4 : ℝ) + ((517/1000 : ℝ) + ((277/500 : ℝ) - (517/1000 : ℝ)) * t) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  exact short_pair_affine_unit_reserve (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_unit_reserve_3 original_short_unit_reserve_4 ht

theorem original_short_secant_segment_34 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (21/25 : ℝ) + ((91/100 : ℝ) - (21/25 : ℝ)) * t
    let U := (721/1000 : ℝ) + ((703/1000 : ℝ) - (721/1000 : ℝ)) * t
    let R := (161/250 : ℝ) + ((667/1000 : ℝ) - (161/250 : ℝ)) * t
    0 < R * P + ((7 / 5 : ℝ) - P) / (87 / 100 : ℝ) * U - 1 := by
  dsimp only
  have h0 := sq_nonneg t
  have h1 := sq_nonneg (1 - t)
  have h2 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith only [h0, h1, h2]

theorem original_short_unit_segment_34 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((721/1000 : ℝ) + ((703/1000 : ℝ) - (721/1000 : ℝ)) * t) ^ (17 / 4 : ℝ) + ((277/500 : ℝ) + ((591/1000 : ℝ) - (277/500 : ℝ)) * t) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  exact short_pair_affine_unit_reserve (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_unit_reserve_4 original_short_unit_reserve_5 ht

theorem original_short_secant_segment_45 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (91/100 : ℝ) + ((49/50 : ℝ) - (91/100 : ℝ)) * t
    let U := (703/1000 : ℝ) + ((67/100 : ℝ) - (703/1000 : ℝ)) * t
    let R := (667/1000 : ℝ) + ((693/1000 : ℝ) - (667/1000 : ℝ)) * t
    0 < R * P + ((7 / 5 : ℝ) - P) / (87 / 100 : ℝ) * U - 1 := by
  dsimp only
  have h0 := sq_nonneg t
  have h1 := sq_nonneg (1 - t)
  have h2 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith only [h0, h1, h2]

theorem original_short_unit_segment_45 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((703/1000 : ℝ) + ((67/100 : ℝ) - (703/1000 : ℝ)) * t) ^ (17 / 4 : ℝ) + ((591/1000 : ℝ) + ((319/500 : ℝ) - (591/1000 : ℝ)) * t) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  exact short_pair_affine_unit_reserve (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_unit_reserve_5 original_short_unit_reserve_6 ht

theorem original_short_first_diagonal_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (57 / 100 : ℝ) + ((74 / 100 : ℝ) - (57 / 100 : ℝ)) * t
    let D := (318 / 1000 : ℝ) + ((463 / 1000 : ℝ) - (318 / 1000 : ℝ)) * t
    P / (((7 / 5 : ℝ) - P) / (87 / 100 : ℝ) + 100 / 119) ≤ D := by
  let P : ℝ := (57 / 100 : ℝ) + ((74 / 100 : ℝ) - (57 / 100 : ℝ)) * t
  have hP : P ≤ (74 / 100 : ℝ) := by dsimp only [P]; nlinarith only [ht.2]
  have hd : 0 < ((7 / 5 : ℝ) - P) / (87 / 100 : ℝ) + 100 / 119 := by linarith only [hP]
  apply (div_le_iff₀ hd).mpr
  dsimp only [P]
  have h0 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith only [h0, ht.1, ht.2]

end HlawkaSchatten.AboveExponent.UpperRay
