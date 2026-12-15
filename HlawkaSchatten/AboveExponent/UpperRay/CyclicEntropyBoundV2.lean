module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The original entropy tangent in the fixed-parameter cyclic logarithmic rate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem log_eight_twentyfifths_lower :
    -(29 / 25 : ℝ) ≤ Real.log (8 / 25 : ℝ) := by
  have hp : (25 / 8 : ℝ) ≤ (509 / 500 : ℝ) ^ (64 : ℕ) := by norm_num
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 25 / 8) hp
  rw [Real.log_pow] at hl
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 509 / 500)
  have hi : Real.log (8 / 25 : ℝ) = -Real.log (25 / 8 : ℝ) := by
    rw [show (8 / 25 : ℝ) = (25 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hi]
  norm_num at hl ht
  linarith only [hl, ht]

theorem neg_mul_log_upper {x : ℝ} (hx : 0 ≤ x) :
    -(x * Real.log x) ≤ (8 / 25 : ℝ) + (4 / 25 : ℝ) * x := by
  rcases hx.eq_or_lt with hz | hpos
  · subst x
    norm_num
  · have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 8 / 25) hpos)
    rw [Real.log_div (by norm_num : (8 / 25 : ℝ) ≠ 0) hpos.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have he : x * ((8 / 25 : ℝ) / x - 1) = (8 / 25 : ℝ) - x := by
      field_simp [hpos.ne'] <;> ring
    rw [he] at hm
    have ht := mul_le_mul_of_nonneg_left log_eight_twentyfifths_lower hpos.le
    nlinarith only [hm, ht]

end HlawkaSchatten.AboveExponent.UpperRay
