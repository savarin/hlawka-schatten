module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicGrowthParameters
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicSeventyDenominatorV2

/-! Growth of the actual fixed .70 cyclic-slope numerator, with the same norm denominator. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem positive_power_step {b p : ℝ} (hb : 0 < b) :
    b ^ (p - 1) = b ^ (13 / 4 : ℝ) * Real.exp (Real.log b * (p - 17 / 4)) := by
  rw [show p - 1 = (13 / 4 : ℝ) + (p - 17 / 4) by ring, Real.rpow_add hb]
  simp only [Real.rpow_def_of_pos hb]

theorem cyclic_pair_power_step_upper {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 / 20 : ℝ) ^ (p - 1) ≤ (3 / 20 : ℝ) ^ (13 / 4 : ℝ) *
      Real.exp (Real.log (7 / 10 : ℝ) * (p - 17 / 4)) := by
  rw [positive_power_step (by norm_num : (0 : ℝ) < 3 / 20)]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 20)
    (by norm_num : (3 / 20 : ℝ) ≤ 7 / 10)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (by linarith : 0 ≤ p - 17 / 4)))
    (by positivity)

theorem cyclic_seventy_A_denominator {p : ℝ} :
    cyclicA p (7 / 10 : ℝ) ^ (p - 1) =
      (2 + (7 / 10 : ℝ) ^ p) ^ ((p - 1) / p) := by
  rw [cyclicA, add_comm ((7 / 10 : ℝ) ^ p) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 + (7 / 10 : ℝ) ^ p)]
  congr 1
  ring

theorem cyclic_seventy_slope_numerator_growth {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    3 * (3 : ℝ) ^ (-(1 / p)) *
        ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
            cyclicA p (7 / 10 : ℝ) ^ (p - 1) + 2 * (3 / 20 : ℝ) ^ (p - 1)) ≤
      (3 * (3 : ℝ) ^ (-(4 / 17 : ℝ)) *
        ((683 / 500 : ℝ) * (7 / 10 : ℝ) ^ (13 / 4 : ℝ) /
            (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) +
          2 * (3 / 20 : ℝ) ^ (13 / 4 : ℝ))) *
        Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p) +
          Real.log (7 / 10 : ℝ) * (p - 17 / 4)) := by
  let a0 : ℝ := (3 : ℝ) ^ (-(4 / 17 : ℝ))
  let D0 : ℝ := (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ)
  let v : ℝ := Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p))
  let w : ℝ := Real.exp (Real.log (7 / 10 : ℝ) * (p - 17 / 4))
  have hD0 : 0 < D0 := by dsimp only [D0]; positivity
  have hDp : 0 < cyclicA p (7 / 10 : ℝ) ^ (p - 1) :=
    Real.rpow_pos_of_pos (cyclicA_pos (by norm_num)) _
  have hDen := cyclic_seventy_denominator_lower hp
  rw [← cyclic_seventy_A_denominator (p := p)] at hDen
  have hT := positive_power_step (p := p) (by norm_num : (0 : ℝ) < 7 / 10)
  have hprod1 := mul_le_mul_of_nonneg_right (cyclic_a_A_exponential_growth hp)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) (p - 1))
  have hpay1 : (3 : ℝ) ^ (-(1 / p)) *
      ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
        cyclicA p (7 / 10 : ℝ) ^ (p - 1)) ≤
      (a0 * (683 / 500 : ℝ) * (7 / 10 : ℝ) ^ (13 / 4 : ℝ) / D0) * (v * w) := by
    calc
      _ = (((3 : ℝ) ^ (-(1 / p)) * (2 - 1 / cyclicConstant p)) *
          (7 / 10 : ℝ) ^ (p - 1)) / cyclicA p (7 / 10 : ℝ) ^ (p - 1) := by ring
      _ ≤ ((a0 * (683 / 500 : ℝ) * v) * (7 / 10 : ℝ) ^ (p - 1)) /
          cyclicA p (7 / 10 : ℝ) ^ (p - 1) :=
        div_le_div_of_nonneg_right hprod1 hDp.le
      _ = ((a0 * (683 / 500 : ℝ) * v) * ((7 / 10 : ℝ) ^ (13 / 4 : ℝ) * w)) /
          cyclicA p (7 / 10 : ℝ) ^ (p - 1) := by rw [hT]
      _ ≤ ((a0 * (683 / 500 : ℝ) * v) * ((7 / 10 : ℝ) ^ (13 / 4 : ℝ) * w)) / D0 :=
        div_le_div_of_nonneg_left (by dsimp only [a0, v, w]; positivity) hD0 hDen
      _ = _ := by ring
  have hprod2 := mul_le_mul (cyclic_a_exponential_growth hp) (cyclic_pair_power_step_upper hp)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) (p - 1))
    (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (-(4 / 17 : ℝ)) *
      Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p)))
  have hpay2 : (3 : ℝ) ^ (-(1 / p)) * (2 * (3 / 20 : ℝ) ^ (p - 1)) ≤
      (2 * a0 * (3 / 20 : ℝ) ^ (13 / 4 : ℝ)) * (v * w) := by
    dsimp only [a0, v, w]
    nlinarith only [hprod2]
  have he : Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p) +
      Real.log (7 / 10 : ℝ) * (p - 17 / 4)) = v * w := by rw [Real.exp_add]
  rw [he]
  dsimp only [a0, D0] at hpay1 hpay2
  simp only [div_eq_mul_inv] at hpay1 hpay2 ⊢
  nlinarith only [hpay1, hpay2]

end HlawkaSchatten.AboveExponent.UpperRay
