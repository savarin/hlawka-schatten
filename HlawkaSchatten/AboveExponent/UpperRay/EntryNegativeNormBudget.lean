module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryNormSegmentsV2

/-! Exact equation7-to-equation12 two-power budget transport, before mass endpoint specialization. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem entry_negative_norm_budget {s A B P Y Z delta G T : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z)
    (hdelta : 0 ≤ delta) (hG : 0 ≤ G) (hT : 0 ≤ T) (hBpower : B ^ s = A)
    (hPbudget : (1 / P) ^ s ≤ A / Y ^ s + 1 / Z ^ s)
    (hfirst : B * delta / Y ≤ G) (hsecond : delta / Z ≤ G * T / B) :
    delta / P ≤ G * (1 + T ^ s / A) ^ (1 / s) := by
  have hfirstR := Real.rpow_le_rpow (div_nonneg (mul_nonneg hB.le hdelta) hY.le) hfirst hs.le
  rw [Real.div_rpow (mul_nonneg hB.le hdelta) hY.le,
    Real.mul_rpow hB.le hdelta, hBpower] at hfirstR
  have hsecondR := Real.rpow_le_rpow (div_nonneg hdelta hZ.le) hsecond hs.le
  rw [Real.div_rpow hdelta hZ.le,
    Real.div_rpow (mul_nonneg hG hT) hB.le, Real.mul_rpow hG hT, hBpower] at hsecondR
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hP.le, Real.one_rpow] at hPbudget
  have hbudget := mul_le_mul_of_nonneg_left hPbudget (Real.rpow_nonneg hdelta s)
  have hnum : delta ^ s / P ^ s ≤ G ^ s * (1 + T ^ s / A) := by
    simp only [div_eq_mul_inv] at hbudget hfirstR hsecondR ⊢
    nlinarith only [hbudget, hfirstR, hsecondR]
  have hbase : 0 < 1 + T ^ s / A := by positivity
  apply (Real.rpow_le_rpow_iff (div_nonneg hdelta hP.le)
    (mul_nonneg hG (Real.rpow_nonneg hbase.le _)) hs).mp
  rw [Real.div_rpow hdelta hP.le, Real.mul_rpow hG (Real.rpow_nonneg hbase.le _),
    ← Real.rpow_mul hbase.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  exact hnum

end HlawkaSchatten.AboveExponent.UpperRay
