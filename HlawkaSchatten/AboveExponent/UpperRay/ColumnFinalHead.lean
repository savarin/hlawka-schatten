module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairHeadMass
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed

/-! Original final .714 pair-entry and .928 head bounds, with signed actual mass and zero cases. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column_rho714_actual_off {n P u w v : ℝ} (hn : n ∈ Icc (21 / 100 : ℝ) 1)
    (hP : 0 < P) (hlinear : (7 / 5 : ℝ) - (87 / 100 : ℝ) * n ≤ P)
    (hu : (5 / 8 : ℝ) ≤ u) (hw : w ∈ Icc (0 : ℝ) 1)
    (hactual : P * v = w - n * u) : v ≤ (357 / 500 : ℝ) * w := by
  have hn0 : 0 ≤ n := by linarith only [hn.1]
  have hU := mul_le_mul_of_nonneg_left hw.2 (by norm_num : (0 : ℝ) ≤ 5 / 8)
  have hwu : (5 / 8 : ℝ) * w ≤ u := by linarith only [hU, hu]
  have hprod := mul_le_mul_of_nonneg_left hwu hn0
  have hpay := original_column_rho714_linear hn.1
  have hPscale := mul_le_mul_of_nonneg_left hlinear
    (by norm_num : (0 : ℝ) ≤ 357 / 500)
  have hpayP : 1 - (5 / 8 : ℝ) * n ≤ (357 / 500 : ℝ) * P := by
    linarith only [hpay, hPscale]
  have hscale := mul_le_mul_of_nonneg_right hpayP hw.1
  apply (mul_le_mul_iff_left₀ hP).mp
  nlinarith only [hactual, hprod, hscale]

theorem original_final_head_mass_budget :
    (116 / 125 : ℝ) ^ (17 / 4 : ℝ) + (357 / 500 : ℝ) ^ (17 / 4 : ℝ) +
      (11 / 25 : ℝ) ^ (17 / 4 : ℝ) < 1 := by
  have h0 : (116 / 125 : ℝ) ^ (17 / 4 : ℝ) ≤ (729 / 1000 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 116) (b := 125) (c := 729) (d := 1000) (m := 17) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have h1 : (357 / 500 : ℝ) ^ (17 / 4 : ℝ) ≤ (239 / 1000 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 357) (b := 500) (c := 239) (d := 1000) (m := 17) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have h2 : (11 / 25 : ℝ) ^ (17 / 4 : ℝ) ≤ (31 / 1000 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 11) (b := 25) (c := 31) (d := 1000) (m := 17) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  linarith only [h0, h1, h2]

theorem column_actual_final_head {p b w0 w1 v0 v1 : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hb : b ∈ Icc (0 : ℝ) 1)
    (hw0 : w0 ∈ Icc (0 : ℝ) 1) (hw1 : w1 ∈ Icc (0 : ℝ) 1)
    (hmass : w0 ^ p + w1 ^ p ≤ 1)
    (hv0 : -(11 / 25 : ℝ) ≤ v0) (hv1 : -(11 / 25 : ℝ) ≤ v1)
    (hup0 : v0 ≤ (357 / 500 : ℝ) * w0) (hup1 : v1 ≤ (357 / 500 : ℝ) * w1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) : (116 / 125 : ℝ) < b := by
  have hp0 : 0 < p := by linarith only [hp]
  have hoff := signed_two_off_mass hp0 (by norm_num : (0 : ℝ) ≤ 11 / 25)
    (by norm_num : (11 / 25 : ℝ) ≤ 357 / 500)
    (by norm_num : (0 : ℝ) ≤ 357 / 500) hw0 hw1 hmass hv0 hv1 hup0 hup1
  have hR := Real.rpow_le_rpow_of_exponent_ge'
    (by norm_num : (0 : ℝ) ≤ 357 / 500) (by norm_num : (357 / 500 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 17 / 4) hp
  have hg := Real.rpow_le_rpow_of_exponent_ge'
    (by norm_num : (0 : ℝ) ≤ 11 / 25) (by norm_num : (11 / 25 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 17 / 4) hp
  have hbpow := Real.rpow_le_rpow_of_exponent_ge' hb.1 hb.2
    (by norm_num : (0 : ℝ) ≤ 17 / 4) hp
  have hstrict : (116 / 125 : ℝ) ^ (17 / 4 : ℝ) < b ^ (17 / 4 : ℝ) := by
    linarith only [hoff, hactual, hR, hg, hbpow, original_final_head_mass_budget]
  exact (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 116 / 125) hb.1
    (by norm_num : (0 : ℝ) < 17 / 4)).mp hstrict

theorem column_final_total_floor {P b w n d : ℝ} (hP : (57 / 100 : ℝ) ≤ P)
    (hb : (116 / 125 : ℝ) ≤ b) (hn : n ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w)
    (hd : d ≤ (119 / 100 : ℝ) * w) (hactual : P * b = w + n * d) :
    (6 / 25 : ℝ) < w := by
  have hPb := mul_le_mul (show (57 / 100 : ℝ) ≤ P from hP) hb
    (by norm_num : (0 : ℝ) ≤ 116 / 125) (by linarith only [hP] : 0 ≤ P)
  have hnD := mul_le_mul_of_nonneg_left hd hn.1
  have hnW := mul_le_mul_of_nonneg_right hn.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 119 / 100) hw)
  nlinarith only [hPb, hactual, hnD, hnW]

end HlawkaSchatten.AboveExponent.UpperRay
