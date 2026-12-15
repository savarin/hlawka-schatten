module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairDiagonalSegments

/-! Original all-exponent short-diagonal transport; no changed data or exponent mesh. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem short_diagonal_exponent_transport {p D w d W : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hD : 0 < D) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hW : 0 ≤ W) (hww : w ≤ W) (hWs : W ≤ D ^ (1 / p))
    (hcs : (11 / 25 : ℝ) ≤ D ^ (1 / p))
    (hfixed : (639 / 1000 : ℝ) * W ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ))
    (hstationary : (1361 / 1000 : ℝ) * d ^ (p - 1) ≤
      (639 / 1000 : ℝ) * w ^ (p - 1) + 2 * (11 / 25 : ℝ) ^ (p - 1)) :
    d ^ p ≤ D ^ (17 / 4 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hDelta : 0 ≤ p - 17 / 4 := by linarith only [hp]
  have hsexp : p - 1 = (13 / 4 : ℝ) + (p - 17 / 4) := by ring
  have hwr := Real.rpow_le_rpow hw (hww.trans hWs) hDelta
  have hcr := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 11 / 25) hcs hDelta
  rw [← Real.rpow_mul hD.le] at hwr hcr
  have he : (1 / p) * (p - 17 / 4) = (p - 17 / 4) / p := by ring
  rw [he] at hwr hcr
  have hwbase := Real.rpow_le_rpow hw hww (by norm_num : (0 : ℝ) ≤ 13 / 4)
  have hwbound : w ^ (p - 1) ≤ W ^ (13 / 4 : ℝ) * D ^ ((p - 17 / 4) / p) := by
    rw [hsexp, Real.rpow_add_of_nonneg hw (by norm_num) hDelta]
    exact mul_le_mul hwbase hwr (Real.rpow_nonneg hw _) (Real.rpow_nonneg hW _)
  have hcbound : (11 / 25 : ℝ) ^ (p - 1) ≤
      (11 / 25 : ℝ) ^ (13 / 4 : ℝ) * D ^ ((p - 17 / 4) / p) := by
    rw [hsexp, Real.rpow_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 25)
      (by norm_num) hDelta]
    exact mul_le_mul_of_nonneg_left hcr (Real.rpow_nonneg (by norm_num) _)
  have hscale : 0 < D ^ ((p - 17 / 4) / p) := Real.rpow_pos_of_pos hD _
  have hupper := mul_lt_mul_of_pos_right hfixed hscale
  have hbound : (1361 / 1000 : ℝ) * d ^ (p - 1) <
      (1361 / 1000 : ℝ) * D ^ ((17 / 4 : ℝ) * (p - 1) / p) := by
    have heD : D ^ (13 / 4 : ℝ) * D ^ ((p - 17 / 4) / p) =
        D ^ ((17 / 4 : ℝ) * (p - 1) / p) := by
      rw [← Real.rpow_add hD]
      congr 1
      field_simp [hp0.ne'] <;> ring
    rw [← heD]
    nlinarith only [hstationary, hwbound, hcbound, hupper]
  by_contra hnot
  have hbad : D ^ (17 / 4 : ℝ) < d ^ p := lt_of_not_ge hnot
  have hlow := Real.rpow_lt_rpow (Real.rpow_nonneg hD.le _) hbad
    (div_pos (show 0 < p - 1 by linarith only [hp]) hp0)
  rw [← Real.rpow_mul hD.le, ← Real.rpow_mul hd] at hlow
  have he1 : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  have he0 : (17 / 4 : ℝ) * ((p - 1) / p) = (17 / 4 : ℝ) * (p - 1) / p := by ring
  rw [he1, he0] at hlow
  nlinarith only [hbound, hlow]

end HlawkaSchatten.AboveExponent.UpperRay
