module

public import HlawkaSchatten.AboveExponent.Calculus.PowerRemainder
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! The explicit lower fence below the total reference in Appendix Q, section 7. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Calculus

theorem powerRemainder_below_reference_lower {p x y : ℝ}
    (hp : 2 < p) (hy : 0 < y) (hxy : x < y) :
    y ^ (p - 2) * (1 - x / y - 1 / p) / (1 - x / y) ^ 2 ≤
      powerRemainder p x y := by
  have hp0 : 0 < p := by linarith
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne
  have hden : 0 < p * (x - y) ^ 2 := mul_pos hp0 (sq_pos_of_ne_zero hdiff)
  have hratio : 0 < 1 - x / y := by
    have h := (div_lt_one hy).mpr hxy
    linarith
  have hpower : y ^ p = y ^ (p - 2) * y ^ 2 := by
    calc
      y ^ p = y ^ ((p - 2) + 2) := by congr 1; ring
      _ = y ^ (p - 2) * y ^ (2 : ℝ) := Real.rpow_add hy _ _
      _ = y ^ (p - 2) * y ^ 2 := by norm_num
  have he : y ^ (p - 2) * (1 - x / y - 1 / p) / (1 - x / y) ^ 2 =
      (-y ^ p - p * y ^ (p - 2) * y * (x - y)) / (p * (x - y) ^ 2) := by
    rw [hpower]
    field_simp [hp0.ne', hy.ne', hdiff, hratio.ne']
    <;> ring
  rw [he]
  apply (div_le_iff₀ hden).mpr
  have h := abs_rpow_eq_linear_add_powerRemainder hp x y
  rw [abs_of_pos hy] at h
  have hnonneg := Real.rpow_nonneg (abs_nonneg x) p
  nlinarith only [h, hnonneg]

end HlawkaSchatten.AboveExponent.UpperRay
