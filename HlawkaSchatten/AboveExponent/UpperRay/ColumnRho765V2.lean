module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed
public import HlawkaSchatten.AboveExponent.UpperRay.M0Concavity

/-! Original rho=.765 payment from the already-proved actual M0 concavity and exact original endpoints. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column_rho765_M0_line {n : ℝ} (hn : n ∈ Icc (61 / 100 : ℝ) 1) :
    (1 - (113 / 200 : ℝ) * n) / (153 / 200 : ℝ) ≤ upperRayM0 ((83 / 50 : ℝ) - n) (1 + n) := by
  let a := (1 - n) / (39 / 100 : ℝ)
  let b := (n - (61 / 100 : ℝ)) / (39 / 100 : ℝ)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hn.2) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hn.1) (by norm_num)
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hmix := upperRayM0_concave_mix
    (Y0 := (21 / 20 : ℝ)) (Z0 := (161 / 100 : ℝ)) (Y1 := (33 / 50 : ℝ)) (Z1 := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hab
  have heY : a * (21 / 20 : ℝ) + b * (33 / 50 : ℝ) = (83 / 50 : ℝ) - n := by
    dsimp only [a, b]; ring
  have heZ : a * (161 / 100 : ℝ) + b * 2 = 1 + n := by dsimp only [a, b]; ring
  rw [heY, heZ] at hmix
  have h0 := original_column_rho765_M0_061
  have h1 := original_column_rho765_M0_100
  change (257 / 300 : ℝ) ≤ upperRayM0 (21 / 20 : ℝ) (161 / 100 : ℝ) at h0
  simp only [div_one] at h1
  change (29 / 51 : ℝ) ≤ upperRayM0 (33 / 50 : ℝ) 2 at h1
  have h0a := mul_le_mul_of_nonneg_left h0 ha
  have h1b := mul_le_mul_of_nonneg_left h1 hb
  have heT : a * (257 / 300 : ℝ) + b * (29 / 51 : ℝ) =
      (1 - (113 / 200 : ℝ) * n) / (153 / 200 : ℝ) := by dsimp only [a, b]; ring
  rw [← heT]
  exact (add_le_add h0a h1b).trans hmix

theorem column_rho765_pair_payment {n P : ℝ} (hn : n ∈ Icc (21 / 100 : ℝ) 1)
    (hlinear : (7 / 5 : ℝ) - (87 / 100 : ℝ) * n ≤ P)
    (hM0 : upperRayM0 ((83 / 50 : ℝ) - n) (1 + n) ≤ P) :
    1 - (113 / 200 : ℝ) * n ≤ (153 / 200 : ℝ) * P := by
  by_cases hsmall : n ≤ (61 / 100 : ℝ)
  · have h := original_column_rho765_linear hsmall
    have hm := mul_le_mul_of_nonneg_left hlinear (by norm_num : (0 : ℝ) ≤ 153 / 200)
    linarith only [h, hm]
  · have h := (column_rho765_M0_line ⟨by linarith only [hsmall], hn.2⟩).trans hM0
    have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 153 / 200)).mp h
    nlinarith only [hm]

theorem column_rho765_actual_off {n P u w v : ℝ} (hn : n ∈ Icc (21 / 100 : ℝ) 1)
    (hP : 0 < P) (hlinear : (7 / 5 : ℝ) - (87 / 100 : ℝ) * n ≤ P)
    (hM0 : upperRayM0 ((83 / 50 : ℝ) - n) (1 + n) ≤ P)
    (hu : (113 / 200 : ℝ) ≤ u) (hw : w ∈ Icc (0 : ℝ) 1)
    (hactual : P * v = w - n * u) : v ≤ (153 / 200 : ℝ) * w := by
  have hn0 : 0 ≤ n := by linarith only [hn.1]
  have hU := mul_le_mul_of_nonneg_left hw.2 (by norm_num : (0 : ℝ) ≤ 113 / 200)
  have hwu : (113 / 200 : ℝ) * w ≤ u := by linarith only [hU, hu]
  have hprod := mul_le_mul_of_nonneg_left hwu hn0
  have hpay := column_rho765_pair_payment hn hlinear hM0
  have hscale := mul_le_mul_of_nonneg_right hpay hw.1
  apply (mul_le_mul_iff_left₀ hP).mp
  nlinarith only [hactual, hprod, hscale]

end HlawkaSchatten.AboveExponent.UpperRay
