module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicParameterLog

/-! A completed-square exponential bound for the original fixed .70 norm denominator. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem shifted_exponential_moment_upper {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) :
    p * (p - 1) * c * Real.exp (-c * p) ≤
      4 * Real.exp (-2) * Real.exp (-c / 2) / c := by
  let y := c * (p - 1 / 2)
  have hy : 0 ≤ y := mul_nonneg hc.le (by linarith)
  have hmax := quadratic_exp_decay_bound hy
  have hs : p * (p - 1) ≤ (p - 1 / 2) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hs
    (mul_nonneg hc.le (Real.exp_pos (-c * p)).le)
  have he : Real.exp (-c * p) = Real.exp (-y) * Real.exp (-c / 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [y]
    ring
  calc
    _ ≤ (p - 1 / 2) ^ 2 * c * Real.exp (-c * p) := by nlinarith only [hm]
    _ = (y ^ 2 * Real.exp (-y)) * (Real.exp (-c / 2) / c) := by
      rw [he]
      dsimp only [y]
      field_simp [hc.ne'] <;> ring
    _ ≤ (4 * Real.exp (-2)) * (Real.exp (-c / 2) / c) :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    _ = _ := by ring

theorem shifted_exponential_constant_budget {c : ℝ} (hc : (71 / 200 : ℝ) ≤ c) :
    2 * Real.exp (-2) * Real.exp (-c / 2) / c ≤ (2 / 3 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hhalf : (471 / 400 : ℝ) ≤ Real.exp (c / 2) := by
    linarith only [Real.add_one_le_exp (c / 2), hc]
  have hprod := mul_le_mul hc exp_two_lower (by norm_num : (0 : ℝ) ≤ 73 / 10) hc0.le
  have hprod2 := mul_le_mul hprod hhalf (by norm_num : (0 : ℝ) ≤ 471 / 400)
    (mul_nonneg hc0.le (Real.exp_pos 2).le)
  have hthree : (3 : ℝ) ≤ c * Real.exp 2 * Real.exp (c / 2) :=
    (by norm_num : (3 : ℝ) ≤ (71 / 200 : ℝ) * (73 / 10 : ℝ) * (471 / 400 : ℝ)).trans hprod2
  have he : 2 * Real.exp (-2) * Real.exp (-c / 2) / c =
      2 / (c * Real.exp 2 * Real.exp (c / 2)) := by
    rw [show -c / 2 = -(c / 2) by ring, Real.exp_neg, Real.exp_neg]
    field_simp [hc0.ne', Real.exp_ne_zero (2 : ℝ), Real.exp_ne_zero (c / 2)] <;> ring
  rw [he]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hthree

theorem cyclic_norm_denominator_penalty {p c : ℝ} (hp : 1 ≤ p)
    (hc : (71 / 200 : ℝ) ≤ c) :
    p * (p - 1) * c * Real.exp (-c * p) / (2 + Real.exp (-c * p)) ≤ (2 / 3 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hN : 0 ≤ p * (p - 1) * c * Real.exp (-c * p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc0.le)
      (Real.exp_pos _).le
  calc
    _ ≤ (p * (p - 1) * c * Real.exp (-c * p)) / 2 :=
      div_le_div_of_nonneg_left hN (by norm_num)
        (by linarith only [(Real.exp_pos (-c * p)).le])
    _ ≤ (4 * Real.exp (-2) * Real.exp (-c / 2) / c) / 2 :=
      div_le_div_of_nonneg_right (shifted_exponential_moment_upper hp hc0) (by norm_num)
    _ = 2 * Real.exp (-2) * Real.exp (-c / 2) / c := by ring
    _ ≤ (2 / 3 : ℝ) := shifted_exponential_constant_budget hc

end HlawkaSchatten.AboveExponent.UpperRay
