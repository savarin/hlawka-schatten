module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairRootEnvelopeV3
public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairTableFamilyV2

/-! Original second-block diagonal inequality on the whole three closed segments. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_diagonal_affine_transfer {P0 P1 D0 D1 : ℝ}
    (hP : P0 ≤ P1) (hD : D0 ≤ D1) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (h0 : (639 / 1000 : ℝ) * (max 0 (P0 - ((7 / 5 - P0) / (87 / 100)) * D0)) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D0 ^ (13 / 4 : ℝ))
    (h1 : (639 / 1000 : ℝ) * (max 0 (P1 - ((7 / 5 - P1) / (87 / 100)) * D1)) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D1 ^ (13 / 4 : ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := P0 + (P1 - P0) * t
    let D := D0 + (D1 - D0) * t
    (639 / 1000 : ℝ) * (max 0 (P - ((7 / 5 - P) / (87 / 100)) * D)) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ) := by
  let P := P0 + (P1 - P0) * t
  let D := D0 + (D1 - D0) * t
  let w0 := max 0 (P0 - ((7 / 5 - P0) / (87 / 100)) * D0)
  let w1 := max 0 (P1 - ((7 / 5 - P1) / (87 / 100)) * D1)
  let w := max 0 (P - ((7 / 5 - P) / (87 / 100)) * D)
  have hw0 : 0 ≤ w0 := le_max_left _ _
  have hw1 : 0 ≤ w1 := le_max_left _ _
  have hw : 0 ≤ w := le_max_left _ _
  have hraw : P - ((7 / 5 - P) / (87 / 100)) * D ≤
      (1 - t) * (P0 - ((7 / 5 - P0) / (87 / 100)) * D0) +
      t * (P1 - ((7 / 5 - P1) / (87 / 100)) * D1) := by
    have hgap := mul_nonneg (mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hD))
      (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    dsimp only [P, D]
    nlinarith only [hgap]
  have hm0 := mul_le_mul_of_nonneg_left (le_max_right 0 (P0 - ((7 / 5 - P0) / (87 / 100)) * D0))
    (sub_nonneg.mpr ht.2)
  have hm1 := mul_le_mul_of_nonneg_left (le_max_right 0 (P1 - ((7 / 5 - P1) / (87 / 100)) * D1)) ht.1
  have hc : 0 ≤ (1 - t) * w0 + t * w1 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hw0) (mul_nonneg ht.1 hw1)
  have hwc : w ≤ (1 - t) * w0 + t * w1 := by
    apply max_le hc
    dsimp only [w0, w1] at *
    linarith only [hraw, hm0, hm1]
  have hmono := short_diagonal_envelope_mono hw hc hwc
  have hconv := short_diagonal_envelope_convex.2 (show w0 ∈ univ from trivial)
    (show w1 ∈ univ from trivial) (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = (1 : ℝ) by ring)
  simp only [smul_eq_mul] at hconv
  have he0 := short_diagonal_envelope_endpoint hw0 hD0 h0
  have he1 := short_diagonal_envelope_endpoint hw1 hD1 h1
  have hstrict : shortDiagonalEnvelope w < (1361 / 1000 : ℝ) ^ (4 / 13 : ℝ) * D := by
    by_cases hOne : t = 1
    · have heD : D = D1 := by dsimp only [D]; rw [hOne]; ring
      have hc1 : shortDiagonalEnvelope w ≤ shortDiagonalEnvelope w1 := by simpa [hOne] using hmono
      rw [heD]
      exact hc1.trans_lt he1
    · have hlt : 0 < 1 - t := by
        have ht' : t < 1 := lt_of_le_of_ne ht.2 hOne
        linarith only [ht']
      have ha := mul_lt_mul_of_pos_left he0 hlt
      have hb := mul_le_mul_of_nonneg_left he1.le ht.1
      dsimp only [D]
      nlinarith only [hmono, hconv, ha, hb]
  have hDt : 0 ≤ D := by
    have ha := mul_nonneg (sub_nonneg.mpr ht.2) hD0
    have hb := mul_nonneg ht.1 hD1
    dsimp only [D]
    nlinarith only [ha, hb]
  have hr := Real.rpow_lt_rpow (short_diagonal_envelope_nonneg w) hstrict
    (by norm_num : (0 : ℝ) < 13 / 4)
  rw [short_diagonal_envelope_power hw,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hDt,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1361 / 1000)] at hr
  norm_num only [show (4 / 13 : ℝ) * (13 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  exact hr

theorem original_short_second_diagonal_segment_23 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (37/50 : ℝ) + ((21/25 : ℝ) - (37/50 : ℝ)) * t
    let D := (517/1000 : ℝ) + ((277/500 : ℝ) - (517/1000 : ℝ)) * t
    (639 / 1000 : ℝ) * (max 0 (P - ((7 / 5 - P) / (87 / 100)) * D)) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ) := by
  exact short_diagonal_affine_transfer (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_second_diagonal_3 original_short_second_diagonal_4 ht

theorem original_short_second_diagonal_segment_34 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (21/25 : ℝ) + ((91/100 : ℝ) - (21/25 : ℝ)) * t
    let D := (277/500 : ℝ) + ((591/1000 : ℝ) - (277/500 : ℝ)) * t
    (639 / 1000 : ℝ) * (max 0 (P - ((7 / 5 - P) / (87 / 100)) * D)) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ) := by
  exact short_diagonal_affine_transfer (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_second_diagonal_4 original_short_second_diagonal_5 ht

theorem original_short_second_diagonal_segment_45 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := (91/100 : ℝ) + ((49/50 : ℝ) - (91/100 : ℝ)) * t
    let D := (591/1000 : ℝ) + ((319/500 : ℝ) - (591/1000 : ℝ)) * t
    (639 / 1000 : ℝ) * (max 0 (P - ((7 / 5 - P) / (87 / 100)) * D)) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ) := by
  exact short_diagonal_affine_transfer (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_short_second_diagonal_5 original_short_second_diagonal_6 ht

end HlawkaSchatten.AboveExponent.UpperRay
