module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! The uniform exponential cost fence in Appendix Q, section 6.
The fixed logarithms are proved with rational power comparisons and logarithm tangents. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay

theorem log_138_le_0323 : Real.log (69 / 50 : ℝ) ≤ (323 / 1000 : ℝ) := by
  have hpower : (69 / 50 : ℝ) ≤ (25063 / 25000 : ℝ) ^ 128 := by norm_num
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 69 / 50) hpower
  rw [Real.log_pow] at hlog
  have hbase := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25063 / 25000)
  norm_num at hlog hbase
  linarith

theorem log_113_gt_012 : (3 / 25 : ℝ) < Real.log (113 / 100 : ℝ) := by
  have hpower : (1031 / 1000 : ℝ) ^ 4 ≤ (113 / 100 : ℝ) := by norm_num
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (1031 / 1000 : ℝ) ^ 4) hpower
  rw [Real.log_pow] at hlog
  have hbase := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0 : ℝ) < 1031 / 1000)
  norm_num at hlog hbase
  linarith

theorem cyclic_log_cost_lt_012 {x : ℝ} (hx : 0 < x) :
    Real.log x + (43 / 50 : ℝ) * (1 - 1 / x) -
      (61 / 50 : ℝ) * (x - 1) < (3 / 25 : ℝ) := by
  have ht := Real.log_le_sub_one_of_pos
    (div_pos hx (by norm_num : (0 : ℝ) < 69 / 50))
  rw [Real.log_div hx.ne' (by norm_num : (69 / 50 : ℝ) ≠ 0)] at ht
  have hlog : Real.log x ≤ (50 / 69 : ℝ) * x - 1 + 323 / 1000 := by
    nlinarith only [ht, log_138_le_0323]
  have hm := mul_le_mul_of_nonneg_right hlog hx.le
  have hpoly : 0 < (49 / 100 : ℝ) * x ^ 2 -
      (1283 / 1000 : ℝ) * x + 43 / 50 := by
    nlinarith [sq_nonneg (100 * x - 131)]
  have hxi : x * (1 / x) = 1 := by field_simp
  by_contra! hbad
  have hbadmul := mul_le_mul_of_nonneg_right hbad hx.le
  nlinarith only [hm, hpoly, hxi, sq_nonneg x, hbadmul]

theorem cyclic_exp_cost_lt_113 {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x + (43 / 50 : ℝ) * (1 - 1 / x) -
      (61 / 50 : ℝ) * (x - 1)) < (113 / 100 : ℝ) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 113 / 100)).mp
  exact (cyclic_log_cost_lt_012 hx).trans log_113_gt_012

end HlawkaSchatten.AboveExponent.UpperRay
