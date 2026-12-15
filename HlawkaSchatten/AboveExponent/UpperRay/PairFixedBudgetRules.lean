module

public import HlawkaSchatten.AboveExponent.UpperRay.PairUniformBudget
public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! Exact fixed comparison rules for the original global and six short-pair endpoints. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem pair_base_antitone {R b b0 : ℝ} (hR : (3 / 20 : ℝ) < R) (hb0 : 0 < b0) (hb : b0 ≤ b) :
    pairFirstBase R b ≤ pairFirstBase R b0 ∧ pairSecondBase R b ≤ pairSecondBase R b0 := by
  have hRpos : 0 < R := by linarith only [hR]
  have hbpos : 0 < b := hb0.trans_le hb
  have hdiff : 0 < 1 - (3 / 20 : ℝ) / R := by
    have h := (div_lt_one hRpos).mpr hR
    linarith only [h]
  have hbpow := Real.rpow_le_rpow hb0.le hb (by norm_num : (0 : ℝ) ≤ 13 / 8)
  have hden := mul_le_mul_of_nonneg_left hbpow
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 4) (sq_nonneg (1 - (3 / 20 : ℝ) / R)))
  have hpow : ((3 / 20 : ℝ) * R / b) ^ (13 / 4 : ℝ) ≤
      ((3 / 20 : ℝ) * R / b0) ^ (13 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) hb0 hb) (by norm_num)
  constructor
  · unfold pairFirstBase
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hRpos.le _)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 17 / 4) (sq_pos_of_pos hdiff))
        (Real.rpow_pos_of_pos hb0 _)) hden
  · unfold pairSecondBase
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)

theorem pair_base_component_fences {R b RU BL GU : ℝ} (hR : (3 / 20 : ℝ) < R) (hb : 0 < b)
    (hRU : R ^ (9 / 4 : ℝ) ≤ RU) (hBL : 0 < BL) (hBpow : BL ≤ b ^ (13 / 8 : ℝ))
    (hGU : ((3 / 20 : ℝ) * R / b) ^ (13 / 4 : ℝ) ≤ GU) :
    pairFirstBase R b ≤ RU / ((17 / 4 : ℝ) * (1 - (3 / 20 : ℝ) / R) ^ 2 * BL) ∧
      pairSecondBase R b ≤ (13 / 4 : ℝ) * GU := by
  have hRpos : 0 < R := by linarith only [hR]
  have hdiff : 0 < 1 - (3 / 20 : ℝ) / R := by
    have h := (div_lt_one hRpos).mpr hR
    linarith only [h]
  have hd : 0 < (17 / 4 : ℝ) * (1 - (3 / 20 : ℝ) / R) ^ 2 * BL := by positivity
  have hden := mul_le_mul_of_nonneg_left hBpow
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 4) (sq_nonneg (1 - (3 / 20 : ℝ) / R)))
  have hfirst := div_le_div_of_nonneg_left (Real.rpow_nonneg hRpos.le (9 / 4 : ℝ)) hd hden
  have hlast := div_le_div_of_nonneg_right hRU hd.le
  constructor
  · exact hfirst.trans hlast
  · exact mul_le_mul_of_nonneg_left hGU (by norm_num)

noncomputable def shortPairHeadFloor (R : ℝ) : ℝ :=
  (1 - R ^ (17 / 4 : ℝ) - (11 / 25 : ℝ) ^ (17 / 4 : ℝ)) ^ (4 / 17 : ℝ)

theorem short_pair_head_floor_lower {R RU GU L : ℝ}
    (hRpow : R ^ (17 / 4 : ℝ) ≤ RU) (hGpow : (11 / 25 : ℝ) ^ (17 / 4 : ℝ) ≤ GU)
    (hbase : 0 ≤ 1 - RU - GU) (hroot : L ≤ (1 - RU - GU) ^ (4 / 17 : ℝ)) :
    L ≤ shortPairHeadFloor R := by
  apply hroot.trans
  exact Real.rpow_le_rpow hbase (by linarith only [hRpow, hGpow]) (by norm_num)

end HlawkaSchatten.AboveExponent.UpperRay
