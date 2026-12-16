/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.StationaryAlgebra

/-! Strict scalar bracket signs from the actual signed polynomial enclosure directions. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem positiveScalarPhi_of_enclosures {r T R W delta G Tu Rh Wplus deltaLo : ℝ}
    (hr : r ≤ 33 / 250) (hT0 : 0 ≤ T) (hTu : T ≤ Tu)
    (hRh : R ≤ Rh) (hRh1 : Rh ≤ 1) (hW : W ≤ Wplus) (hW1 : Wplus ≤ 1)
    (hDelta : deltaLo ≤ delta) (hG : (53 / 50 : ℝ) * r * R ≤ G)
    (hPaid : 0 < (1 - Wplus) * (1 - Rh) +
      (1 + Tu) * (deltaLo - 1 - (1 - (53 / 50 : ℝ) * r) * Rh)) :
    0 < stationaryScalarPhi T R W (delta + G) := by
  have hden : 0 < 1 + T := by linarith only [hT0]
  have hdenU : 0 < 1 + Tu := by linarith only [hT0, hTu]
  have hNum : (1 - Wplus) * (1 - Rh) ≤ (1 - W) * (1 - R) :=
    mul_le_mul (sub_le_sub_left hW 1) (sub_le_sub_left hRh 1)
      (sub_nonneg.mpr hRh1) (sub_nonneg.mpr (hW.trans hW1))
  have hNum0 : 0 ≤ (1 - W) * (1 - R) :=
    mul_nonneg (sub_nonneg.mpr (hW.trans hW1)) (sub_nonneg.mpr (hRh.trans hRh1))
  have hQuot : (1 - Wplus) * (1 - Rh) / (1 + Tu) ≤ (1 - W) * (1 - R) / (1 + T) :=
    (div_le_div_of_nonneg_right hNum hdenU.le).trans
      (div_le_div_of_nonneg_left hNum0 hden (by linarith only [hTu]))
  have hc : 0 ≤ 1 - (53 / 50 : ℝ) * r := by linarith only [hr]
  have hRpaid := mul_le_mul_of_nonneg_left hRh hc
  have hOut : deltaLo - 1 - (1 - (53 / 50 : ℝ) * r) * Rh ≤ delta - 1 - R + G := by
    nlinarith only [hDelta, hG, hRpaid]
  have hpos : 0 < (1 - Wplus) * (1 - Rh) / (1 + Tu) +
      (deltaLo - 1 - (1 - (53 / 50 : ℝ) * r) * Rh) := by
    have h := div_pos hPaid hdenU
    convert h using 1 <;> field_simp [hdenU.ne'] <;> ring
  unfold stationaryScalarPhi
  linarith only [hpos, hQuot, hOut]

/-- `Rl` may be negative: neither substitution changes the actual power or its sign. -/
theorem negativeScalarPhi_of_enclosures {r T R W delta G Td Rl Wminus deltaHi : ℝ}
    (hr : r ≤ 33 / 250) (hTd : 0 ≤ Td) (hT : Td ≤ T)
    (hRl : Rl ≤ R) (hR1 : R ≤ 1) (hW : Wminus ≤ W) (hW1 : W ≤ 1)
    (hDelta : delta ≤ deltaHi) (hG : G ≤ (31 / 20 : ℝ) * r * R)
    (hPaid : (1 - Wminus) * (1 - Rl) +
      (1 + Td) * (deltaHi - 1 - (1 - (31 / 20 : ℝ) * r) * Rl) < 0) :
    stationaryScalarPhi T R W (delta + G) < 0 := by
  have hden : 0 < 1 + T := by linarith only [hTd, hT]
  have hdenD : 0 < 1 + Td := by linarith only [hTd]
  have hNum : (1 - W) * (1 - R) ≤ (1 - Wminus) * (1 - Rl) :=
    mul_le_mul (sub_le_sub_left hW 1) (sub_le_sub_left hRl 1)
      (sub_nonneg.mpr hR1) (sub_nonneg.mpr (hW.trans hW1))
  have hNum0 : 0 ≤ (1 - Wminus) * (1 - Rl) :=
    mul_nonneg (sub_nonneg.mpr (hW.trans hW1)) (sub_nonneg.mpr (hRl.trans hR1))
  have hQuot : (1 - W) * (1 - R) / (1 + T) ≤ (1 - Wminus) * (1 - Rl) / (1 + Td) :=
    (div_le_div_of_nonneg_right hNum hden.le).trans
      (div_le_div_of_nonneg_left hNum0 hdenD (by linarith only [hT]))
  have hc : 0 ≤ 1 - (31 / 20 : ℝ) * r := by linarith only [hr]
  have hRpaid := mul_le_mul_of_nonneg_left hRl hc
  have hOut : delta - 1 - R + G ≤ deltaHi - 1 - (1 - (31 / 20 : ℝ) * r) * Rl := by
    nlinarith only [hDelta, hG, hRpaid]
  have hneg : (1 - Wminus) * (1 - Rl) / (1 + Td) +
      (deltaHi - 1 - (1 - (31 / 20 : ℝ) * r) * Rl) < 0 := by
    have h := div_neg_of_neg_of_pos hPaid hdenD
    convert h using 1 <;> field_simp [hdenD.ne'] <;> ring
  unfold stationaryScalarPhi
  linarith only [hneg, hQuot, hOut]

end HlawkaSchatten.AboveExponent.Uniform
