module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLowerRateV12
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicZBoundsV5
public import HlawkaSchatten.AboveExponent.UpperRay.ReciprocalEnvelopeAnchors

/-! Actual reciprocal-dependent parameter growth in the original fixed .70 slope comparison. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem log_three_upper_for_cyclic_growth : Real.log (3 : ℝ) ≤ (2759 / 2500 : ℝ) := by
  have he : Real.log (3 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [he]
  linarith only [log_three_halves_upper, log_two_upper_for_envelope]

theorem scaled_lower_decay_deficit {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 - ((17 / 4 : ℝ) / p) * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) ≤
      (1 + (67 / 1000 : ℝ) * (17 / 4 : ℝ)) * (1 - (17 / 4 : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have ht := Real.add_one_le_exp (-(67 / 1000 : ℝ) * (p - 17 / 4))
  have hm := mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ (17 / 4 : ℝ) / p by positivity)
  have he : ((17 / 4 : ℝ) / p) * (1 - (67 / 1000 : ℝ) * (p - 17 / 4)) =
      1 - (1 + (67 / 1000 : ℝ) * (17 / 4 : ℝ)) * (1 - (17 / 4 : ℝ) / p) := by
    field_simp [hp0.ne'] <;> ring
  nlinarith only [hm, he]

theorem cyclic_A_exponential_growth {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    2 - 1 / cyclicConstant p ≤ (683 / 500 : ℝ) *
      Real.exp (((317 / 683 : ℝ) * (1 + (67 / 1000 : ℝ) * (17 / 4 : ℝ))) *
        (1 - (17 / 4 : ℝ) / p)) := by
  have hL := cyclic_reciprocal_lower_rate hp
  have hdef := scaled_lower_decay_deficit hp
  have hA : 2 - 1 / cyclicConstant p ≤ (683 / 500 : ℝ) +
      (317 / 500 : ℝ) * (1 + (67 / 1000 : ℝ) * (17 / 4 : ℝ)) *
        (1 - (17 / 4 : ℝ) / p) := by nlinarith only [hL, hdef]
  let k : ℝ := (317 / 683 : ℝ) * (1 + (67 / 1000 : ℝ) * (17 / 4 : ℝ))
  have ht := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (k * (1 - (17 / 4 : ℝ) / p)))
    (by norm_num : (0 : ℝ) ≤ 683 / 500)
  change 2 - 1 / cyclicConstant p ≤ (683 / 500 : ℝ) * Real.exp (k * (1 - (17 / 4 : ℝ) / p))
  dsimp only [k] at ht
  nlinarith only [hA, ht]

theorem cyclic_a_exponential_identity {p : ℝ} (hp : 0 < p) :
    (3 : ℝ) ^ (-(1 / p)) = (3 : ℝ) ^ (-(4 / 17 : ℝ)) *
      Real.exp ((Real.log 3 / (17 / 4 : ℝ)) * (1 - (17 / 4 : ℝ) / p)) := by
  simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [← Real.exp_add]
  congr 1
  field_simp [hp.ne'] <;> ring

theorem cyclic_a_exponential_growth {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 : ℝ) ^ (-(1 / p)) ≤ (3 : ℝ) ^ (-(4 / 17 : ℝ)) *
      Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p)) := by
  have hp0 : 0 < p := by linarith
  have hdelta : 0 ≤ 1 - (17 / 4 : ℝ) / p :=
    sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hcoef : Real.log 3 / (17 / 4 : ℝ) ≤ (43 / 50 : ℝ) := by
    linarith only [log_three_upper_for_cyclic_growth]
  rw [cyclic_a_exponential_identity hp0]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef hdelta)) (by positivity)

theorem cyclic_a_A_exponential_growth {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 : ℝ) ^ (-(1 / p)) * (2 - 1 / cyclicConstant p) ≤
      (3 : ℝ) ^ (-(4 / 17 : ℝ)) * (683 / 500 : ℝ) *
        Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p)) := by
  have hp0 : 0 < p := by linarith
  let k : ℝ := (317 / 683 : ℝ) * (1 + (67 / 1000 : ℝ) * (17 / 4 : ℝ))
  let d : ℝ := 1 - (17 / 4 : ℝ) / p
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hcoef : Real.log 3 / (17 / 4 : ℝ) + k ≤ (43 / 50 : ℝ) := by
    dsimp only [k]
    linarith only [log_three_upper_for_cyclic_growth]
  have he : Real.exp ((Real.log 3 / (17 / 4 : ℝ) + k) * d) =
      Real.exp ((Real.log 3 / (17 / 4 : ℝ)) * d) * Real.exp (k * d) := by
    rw [add_mul, Real.exp_add]
  calc
    _ ≤ (3 : ℝ) ^ (-(1 / p)) * ((683 / 500 : ℝ) * Real.exp (k * d)) :=
      mul_le_mul_of_nonneg_left (cyclic_A_exponential_growth hp) (by positivity)
    _ = (3 : ℝ) ^ (-(4 / 17 : ℝ)) * (683 / 500 : ℝ) *
        Real.exp ((Real.log 3 / (17 / 4 : ℝ) + k) * d) := by
      rw [cyclic_a_exponential_identity hp0, he]
      change _ = (3 : ℝ) ^ (-(4 / 17 : ℝ)) * (683 / 500 : ℝ) *
        (Real.exp ((Real.log 3 / (17 / 4 : ℝ)) * d) * Real.exp (k * d))
      dsimp only [d]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef hd)) (by positivity)

end HlawkaSchatten.AboveExponent.UpperRay
