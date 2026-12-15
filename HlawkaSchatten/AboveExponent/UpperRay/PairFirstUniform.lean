module

public import HlawkaSchatten.AboveExponent.UpperRay.PairUniformPowers

/-! Original Q7 first uniform coefficient, both unweighted K and head-weighted bK. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def pairFirstScaled (p R b : ℝ) : ℝ :=
  (R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2 * b ^ ((p - 1) / 2))) /
    (((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4))

noncomputable def pairFirstBase (R b0 : ℝ) : ℝ :=
  R ^ (9 / 4 : ℝ) / ((17 / 4 : ℝ) * (1 - (3 / 20 : ℝ) / R) ^ 2 * b0 ^ (13 / 8 : ℝ))

theorem pair_first_scaled_upper {p R b b0 k : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hR : (3 / 20 : ℝ) < R) (hb0 : 0 < b0) (hb : b0 ≤ b) (hk : k ≤ 1)
    (hratio : R ^ 2 ≤ (147 / 200 : ℝ) ^ 2 * b0) :
    b ^ k * pairFirstScaled p R b ≤ b0 ^ k * pairFirstBase R b0 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hR0 : 0 < R := by linarith only [hR]
  have hbpos : 0 < b := hb0.trans_le hb
  have hdiff : 0 < 1 - (3 / 20 : ℝ) / R := by
    have h := (div_lt_one hR0).mpr hR
    linarith only [h]
  have hbe : b ^ ((p - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hbpos _).ne'
  have hb0e : b0 ^ (13 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb0 _).ne'
  have hEta : (147 / 200 : ℝ) ^ (p - 17 / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have heL : b ^ k * pairFirstScaled p R b =
      (R ^ (p - 2) * b ^ k / (b ^ ((p - 1) / 2) * (147 / 200 : ℝ) ^ (p - 17 / 4))) /
        ((17 / 4 : ℝ) * (1 - (3 / 20 : ℝ) / R) ^ 2) := by
    unfold pairFirstScaled
    field_simp [hp0.ne', hR0.ne', hdiff.ne', hbe, hEta] <;> ring
  have heR : b0 ^ k * pairFirstBase R b0 =
      (R ^ (9 / 4 : ℝ) * b0 ^ k / b0 ^ (13 / 8 : ℝ)) /
        ((17 / 4 : ℝ) * (1 - (3 / 20 : ℝ) / R) ^ 2) := by
    unfold pairFirstBase
    field_simp [hR0.ne', hdiff.ne', hb0e] <;> ring
  rw [heL, heR]
  exact div_le_div_of_nonneg_right (pair_first_power_uniform hp hR0 hb0 hb hk hratio)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 4) (sq_nonneg _))

theorem pair_first_scaled_original_range {p R b b0 k : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hR : (3 / 20 : ℝ) < R) (hR1 : R ≤ (693 / 1000 : ℝ)) (hb0 : (116 / 125 : ℝ) ≤ b0)
    (hb : b0 ≤ b) (hk : k ≤ 1) :
    b ^ k * pairFirstScaled p R b ≤ b0 ^ k * pairFirstBase R b0 :=
  pair_first_scaled_upper hp hR (by linarith only [hb0]) hb hk
    (pair_radius_eta_square (by linarith only [hR]) hR1 hb0)

end HlawkaSchatten.AboveExponent.UpperRay
