module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact elementary anchors for the fixed t=.70 parameter, without a numerical mesh. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem log_seven_tenths_upper : Real.log (7 / 10 : ℝ) ≤ -(71 / 200 : ℝ) := by
  have hp : (7 / 10 : ℝ) ≤ (12729 / 12800 : ℝ) ^ (64 : ℕ) := by norm_num
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 7 / 10) hp
  rw [Real.log_pow] at hl
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12729 / 12800)
  norm_num at hl ht
  linarith only [hl, ht]

theorem exp_two_lower : (73 / 10 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem quadratic_exp_decay_bound {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 * Real.exp (-y) ≤ 4 * Real.exp (-2) := by
  have ht := Real.add_one_le_exp ((y - 2) / 2)
  have hh : y / 2 ≤ Real.exp ((y - 2) / 2) := by linarith only [ht]
  have hs : (y / 2) ^ 2 ≤ (Real.exp ((y - 2) / 2)) ^ 2 := by
    nlinarith only [hh, hy, (Real.exp_pos ((y - 2) / 2)).le]
  have he : (Real.exp ((y - 2) / 2)) ^ 2 = Real.exp (y - 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-y)).le
  have hc : Real.exp (y - 2) * Real.exp (-y) = Real.exp (-2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hc] at hm
  nlinarith only [hm]

end HlawkaSchatten.AboveExponent.UpperRay
