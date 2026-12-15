module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryPowerSegments

/-! Original equation12 root factor on the entire exponent ray, before its fixed quadratic payment. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_negative_power_factor {s A x : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hA : (1361 / 1000 : ℝ) ≤ A)
    (hx : x ∈ Icc (21 / 100 : ℝ) 1) :
    (1 + (((x + (21 / 100 : ℝ)) / 2) ^ s) / A) ^ (1 / s) ≤
      (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
        (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hAp : 0 < A := by linarith only [hA]
  have hx0 : 0 ≤ (x + (21 / 100 : ℝ)) / 2 := by linarith only [hx.1]
  have hx1 : (x + (21 / 100 : ℝ)) / 2 ≤ (121 / 200 : ℝ) := by linarith only [hx.2]
  have hp0 := Real.rpow_le_rpow hx0 hx1 (by linarith only [hs] : 0 ≤ s)
  have hp1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 121 / 200)
    (by norm_num : (121 / 200 : ℝ) ≤ 1) hs
  have hnum := hp0.trans hp1
  have hd0 := div_le_div_of_nonneg_right hnum hAp.le
  have hd1 := div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 121 / 200) (13 / 4 : ℝ))
    (by norm_num : (0 : ℝ) < 1361 / 1000) hA
  have hbase : 1 + (((x + (21 / 100 : ℝ)) / 2) ^ s) / A ≤
      1 + (121 / 200 : ℝ) ^ (13 / 4 : ℝ) / (1361 / 1000 : ℝ) := by linarith only [hd0, hd1]
  have hbase0 : 0 ≤ 1 + (((x + (21 / 100 : ℝ)) / 2) ^ s) / A := by positivity
  have hB1 : 1 ≤ 1 + (121 / 200 : ℝ) ^ (13 / 4 : ℝ) / (1361 / 1000 : ℝ) := by
    have hn := div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 121 / 200) (13 / 4 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1361 / 1000)
    linarith only [hn]
  have hrec : 1 / s ≤ (4 / 13 : ℝ) := by
    apply (div_le_iff₀ hs0).mpr
    linarith only [hs]
  have hr := Real.rpow_le_rpow hbase0 hbase (one_div_nonneg.mpr hs0.le)
  have hexp := Real.rpow_le_rpow_of_exponent_le hB1 hrec
  have h := hr.trans hexp
  convert! h using 1 <;> norm_num

end HlawkaSchatten.AboveExponent.UpperRay
