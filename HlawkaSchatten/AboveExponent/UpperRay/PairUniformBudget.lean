module

public import HlawkaSchatten.AboveExponent.UpperRay.PairFirstUniform
public import HlawkaSchatten.AboveExponent.UpperRay.PairSecondUniform
public import HlawkaSchatten.AboveExponent.UpperRay.PairQuadraticV3

/-! Original Q7 uniform actual pair coefficients, before their fixed numeric endpoint payments. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def pairUniformCoefficient (p R b : ℝ) : ℝ := pairFirstScaled p R b + pairSecondScaled p R b

theorem pair_uniform_coefficients {p R b b0 : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hR : (3 / 20 : ℝ) < R) (hR1 : R ≤ (693 / 1000 : ℝ)) (hb0 : (116 / 125 : ℝ) ≤ b0)
    (hb : b0 ≤ b) (hb1 : b ≤ 1) :
    pairUniformCoefficient p R b ≤ pairFirstBase R b0 + pairSecondBase R b0 ∧
      b * pairUniformCoefficient p R b ≤ b0 * pairFirstBase R b0 + pairSecondBase R b0 := by
  have hb0pos : 0 < b0 := by linarith only [hb0]
  have hbpos : 0 < b := hb0pos.trans_le hb
  have hRpos : 0 < R := by linarith only [hR]
  have hfirst0 := pair_first_scaled_original_range (k := (0 : ℝ)) hp hR hR1 hb0 hb (by norm_num)
  have hfirst1 := pair_first_scaled_original_range (k := (1 : ℝ)) hp hR hR1 hb0 hb (by norm_num)
  simp only [Real.rpow_zero, one_mul] at hfirst0
  simp only [Real.rpow_one] at hfirst1
  have hsecond := pair_second_scaled_original_range hp hRpos hR1 hb0 hb
  have hnonneg := pair_second_scaled_nonneg hp hRpos.le hbpos
  have hweighted : b * pairSecondScaled p R b ≤ pairSecondBase R b0 := by
    have h := mul_le_mul_of_nonneg_right hb1 hnonneg
    simp only [one_mul] at h
    exact h.trans hsecond
  constructor
  · exact add_le_add hfirst0 hsecond
  · unfold pairUniformCoefficient
    nlinarith only [hfirst1, hweighted]

theorem pair_actual_uniform_quadratic {p b b0 C r v0 v1 R : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hb0 : (116 / 125 : ℝ) ≤ b0) (hb : b0 ≤ b) (hb1 : b ≤ 1) (hC : 0 < C) (hC1 : C ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ (3 / 20 : ℝ))
    (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) (hv0 : |v0| ≤ R) (hv1 : |v1| ≤ R)
    (hR : (3 / 20 : ℝ) < R) (hR1 : R ≤ (693 / 1000 : ℝ)) :
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let Z := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
    let L := 1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))
    L ≤ F * (pairFirstBase R b0 + pairSecondBase R b0) * Z ∧
      b * L ≤ F * (b0 * pairFirstBase R b0 + pairSecondBase R b0) * Z := by
  let F : ℝ := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  let Z : ℝ := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
  let L : ℝ := 1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))
  let K : ℝ := R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2 * b ^ ((p - 1) / 2)) +
    (p - 1) * ((3 / 20 : ℝ) * R / b) ^ (p - 1)
  have hp0 : 0 < p := by linarith only [hp]
  have hbpos : 0 < b := by linarith only [hb, hb0]
  have hF : 0 < F := by dsimp only [F]; positivity
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : K = F * pairUniformCoefficient p R b := by
    unfold pairUniformCoefficient pairFirstScaled pairSecondScaled
    change K = F * (R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2 * b ^ ((p - 1) / 2)) / F +
      ((p - 1) * ((3 / 20 : ℝ) * R / b) ^ (p - 1)) / F)
    rw [← add_div]
    change K = F * (K / F)
    field_simp [hF.ne'] <;> ring
  have hquad := pair_relative_quadratic_upper (by linarith : 2 < p) hbpos hb1 hC hC1 hr hr1
    hunit hactual hv0 hv1 hR
  change L ≤ K * Z at hquad
  rw [he] at hquad
  have hcoeff := pair_uniform_coefficients hp hR hR1 hb0 hb hb1
  have hnorm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff.1 hF.le) hZ
  have hweight := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff.2 hF.le) hZ
  have hbquad := mul_le_mul_of_nonneg_left hquad hbpos.le
  constructor
  · exact hquad.trans hnorm
  · nlinarith only [hbquad, hweight]

end HlawkaSchatten.AboveExponent.UpperRay
