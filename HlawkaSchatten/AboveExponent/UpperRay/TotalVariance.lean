module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The signed quadratic assembly in Appendix Q, section 7.
The analytic lower bounds .575 and .338 are separate obligations. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay

theorem total_variance_scalar_reserve (u v : ℝ) :
    (575 / 1000 - 39 / 100 : ℝ) * u ^ 2 / 2 +
      (39 / 100 : ℝ) * (u - v) ^ 2 / 3 -
      (39 / 100 - 338 / 1000 : ℝ) * v ^ 2 =
      (89 * u - 52 * v) ^ 2 / 35600 + (91 / 44500 : ℝ) * v ^ 2 := by
  ring

theorem total_variance_of_signed_squares (P N U V : ℝ)
    (hP : U ^ 2 / 2 ≤ P) (hN : N ≤ V ^ 2) :
    (39 / 100 : ℝ) * (P + N - (U - V) ^ 2 / 3) ≤
      (575 / 1000 : ℝ) * P + (338 / 1000 : ℝ) * N := by
  have h := total_variance_scalar_reserve U V
  nlinarith [sq_nonneg (89 * U - 52 * V), sq_nonneg V]

theorem positive_sum_square_le_two (a b c : ℝ)
    (h : a ≤ 0 ∨ b ≤ 0 ∨ c ≤ 0) :
    (max a 0 + max b 0 + max c 0) ^ 2 ≤
      2 * ((max a 0) ^ 2 + (max b 0) ^ 2 + (max c 0) ^ 2) := by
  rcases h with ha | hb | hc
  · rw [max_eq_right ha]
    nlinarith [sq_nonneg (max b 0 - max c 0)]
  · rw [max_eq_right hb]
    nlinarith [sq_nonneg (max a 0 - max c 0)]
  · rw [max_eq_right hc]
    nlinarith [sq_nonneg (max a 0 - max b 0)]

theorem nonnegative_square_sum_le (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

theorem positive_negative_decomposition (x : ℝ) :
    x = max x 0 - max (-x) 0 ∧
      x ^ 2 = (max x 0) ^ 2 + (max (-x) 0) ^ 2 := by
  by_cases hx : 0 ≤ x
  · simp only [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    constructor <;> ring
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    simp only [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
    constructor <;> ring

theorem total_signed_variance (a b c : ℝ)
    (h : a ≤ 0 ∨ b ≤ 0 ∨ c ≤ 0) :
    (39 / 100 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) ≤
      (575 / 1000 : ℝ) * ((max a 0) ^ 2 + (max b 0) ^ 2 + (max c 0) ^ 2) +
      (338 / 1000 : ℝ) * ((max (-a) 0) ^ 2 + (max (-b) 0) ^ 2 + (max (-c) 0) ^ 2) := by
  have ha := positive_negative_decomposition a
  have hb := positive_negative_decomposition b
  have hc := positive_negative_decomposition c
  have hsum : a + b + c =
      (max a 0 + max b 0 + max c 0) -
        (max (-a) 0 + max (-b) 0 + max (-c) 0) := by
    linarith [ha.1, hb.1, hc.1]
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 =
      ((max a 0) ^ 2 + (max b 0) ^ 2 + (max c 0) ^ 2) +
        ((max (-a) 0) ^ 2 + (max (-b) 0) ^ 2 + (max (-c) 0) ^ 2) := by
    linarith [ha.2, hb.2, hc.2]
  rw [hsum, hsq]
  apply total_variance_of_signed_squares
  · nlinarith [positive_sum_square_le_two a b c h]
  · exact nonnegative_square_sum_le _ _ _
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

end HlawkaSchatten.AboveExponent.UpperRay
