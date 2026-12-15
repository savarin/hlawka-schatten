module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaFixedV2

/-! Original Q5 counterfactual theta bound d<=1.24z on the entire exponent ray. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem entry_theta_ratio_all {s ell : ℝ} (hs : (13 / 4 : ℝ) ≤ s)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    2 < (2 - ell) * (31 / 25 : ℝ) ^ s - ell * (124 / 119 : ℝ) ^ s := by
  have hB := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 124 / 119) hs
  have hT := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 119 / 100) hs
  have hT1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 119 / 100)
    (by norm_num : (0 : ℝ) ≤ 13 / 4)
  have hbr0 : 0 ≤ (1361 / 1000 : ℝ) * (119 / 100 : ℝ) ^ (13 / 4 : ℝ) - 639 / 1000 := by
    linarith only [hT1]
  have hbr : (1361 / 1000 : ℝ) * (119 / 100 : ℝ) ^ (13 / 4 : ℝ) - 639 / 1000 ≤
      (1361 / 1000 : ℝ) * (119 / 100 : ℝ) ^ s - 639 / 1000 := by linarith only [hT]
  have hprod := mul_le_mul hB hbr hbr0 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 124 / 119) s)
  have he (t : ℝ) : (124 / 119 : ℝ) ^ t *
      ((1361 / 1000 : ℝ) * (119 / 100 : ℝ) ^ t - 639 / 1000) =
      (1361 / 1000 : ℝ) * (31 / 25 : ℝ) ^ t - (639 / 1000 : ℝ) * (124 / 119 : ℝ) ^ t := by
    have hm : ((124 / 119 : ℝ) * (119 / 100 : ℝ)) ^ t =
        (124 / 119 : ℝ) ^ t * (119 / 100 : ℝ) ^ t :=
      Real.mul_rpow (by norm_num) (by norm_num)
    norm_num at hm
    nlinarith only [hm]
  rw [he, he] at hprod
  have hLam := mul_le_mul_of_nonneg_right hell
    (add_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 25) s)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 124 / 119) s))
  nlinarith only [hprod, hLam, original_entry_theta_ratio_fixed]

theorem entry_theta_counterfactual_ratio {s ell d w z : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (htheta : (119 / 100 : ℝ) * w ≤ d)
    (hstationary : (2 - ell) * d ^ s ≤ ell * w ^ s + 2 * z ^ s) : d ≤ (31 / 25 : ℝ) * z := by
  have hs0 : 0 < s := by linarith only [hs]
  have htpos : 0 < (119 / 100 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  have hwd : w ≤ d / (119 / 100 : ℝ) :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 119 / 100)).mpr (by linarith only [htheta])
  have hwR := Real.rpow_le_rpow hw hwd hs0.le
  rw [Real.div_rpow hd (by norm_num : (0 : ℝ) ≤ 119 / 100)] at hwR
  have hLamW := mul_le_mul_of_nonneg_left hwR hell0
  have hew : ell * (d ^ s / (119 / 100 : ℝ) ^ s) =
      (ell / (119 / 100 : ℝ) ^ s) * d ^ s := by ring
  rw [hew] at hLamW
  let c := 2 - ell - ell / (119 / 100 : ℝ) ^ s
  have he : c * (31 / 25 : ℝ) ^ s =
      (2 - ell) * (31 / 25 : ℝ) ^ s - ell * (124 / 119 : ℝ) ^ s := by
    have hr : ((31 / 25 : ℝ) / (119 / 100 : ℝ)) ^ s =
        (31 / 25 : ℝ) ^ s / (119 / 100 : ℝ) ^ s :=
      Real.div_rpow (by norm_num) (by norm_num) s
    norm_num at hr
    rw [hr]
    dsimp only [c]
    ring
  have hcx : 2 < c * (31 / 25 : ℝ) ^ s := by rw [he]; exact entry_theta_ratio_all hs hell
  have hc : 0 < c := by
    by_contra hc
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 25) s)
    linarith only [hcx, hm]
  have hrow : c * d ^ s ≤ 2 * z ^ s := by dsimp only [c]; nlinarith only [hstationary, hLamW]
  by_contra hnot
  have hdp := Real.rpow_lt_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 25) hz)
    (lt_of_not_ge hnot) hs0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 31 / 25) hz] at hdp
  have hmul := mul_lt_mul_of_pos_left hdp hc
  have hbase := mul_le_mul_of_nonneg_right hcx.le (Real.rpow_nonneg hz s)
  nlinarith only [hrow, hmul, hbase]

end HlawkaSchatten.AboveExponent.UpperRay
