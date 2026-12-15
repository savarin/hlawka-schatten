module

public import HlawkaSchatten.AboveExponent.UpperRay.TotalRateTransferV2

/-! Original total-negative reserve by exact fraction transport, with actual cyclic parameters. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem total_negative_scalar_budget {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    let a := (3 : ℝ) ^ (-(1 / p))
    (169 / 500 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
      (1 / cyclicConstant p) / (3 * a ^ 2) *
        (((13 / 17 : ℝ) - (6 / 25 : ℝ) / a) / (1 - (6 / 25 : ℝ) / a) ^ 2) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  let h : ℝ := (17 / 4 : ℝ) / p
  let E : ℝ := Real.exp (-(32 / 125 : ℝ) * (p - 17 / 4))
  let x : ℝ := (6 / 25 : ℝ) / a
  let y : ℝ := (6 / 25 : ℝ) / (193 / 250 : ℝ)
  let f : ℝ → ℝ := fun z => ((13 / 17 : ℝ) - z) / (1 - z) ^ 2
  let c : ℝ := (193 / 250 : ℝ) / 3 * f y
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have haL : (193 / 250 : ℝ) < a := cyclic_a_upper_ray_lower hp
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hxy : x ≤ y := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6 / 25)
    (by norm_num : (0 : ℝ) < 193 / 250) haL.le
  have hy : 0 < y := by norm_num [y]
  have hy1 : y ≤ (1 / 3 : ℝ) := by norm_num [y]
  have hc : 0 ≤ c := by norm_num [c, f, y]
  have hlin := total_fraction_linear_lower hx hxy hy hy1
  change (x / y) * f y ≤ f x at hlin
  have hlambda : 0 ≤ 1 / cyclicConstant p := by
    exact (one_div_pos.mpr (zero_lt_one.trans_le (one_le_cyclicConstant (by linarith : 1 < p)))).le
  have hmodel := mul_le_mul_of_nonneg_left hlin
    (div_nonneg hlambda (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg a)))
  have he : (1 / cyclicConstant p) / (3 * a ^ 2) * ((x / y) * f y) =
      c * ((1 / cyclicConstant p) / a ^ 3) := by
    dsimp only [c, x, y]
    field_simp [ha.ne'] <;> ring
  rw [he] at hmodel
  have hlow := cyclic_reciprocal_div_a_pow_lower hp 3
  norm_num only [Nat.cast_ofNat, show (67 / 1000 : ℝ) + (3 : ℝ) * (63 / 1000 : ℝ) =
    (32 / 125 : ℝ) by norm_num] at hlow
  have hmid := mul_le_mul_of_nonneg_left hlow hc
  have hh : 0 < h := by dsimp only [h]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hanchor := mul_lt_mul_of_pos_right total_negative_anchor (mul_pos hh hE)
  have heta := curvature_eta_decay hp (by norm_num : (32 / 125 : ℝ) ≤ 3 / 10)
  change (147 / 200 : ℝ) ^ (p - 17 / 4) ≤ E at heta
  have hleft := mul_le_mul_of_nonneg_left heta (by positivity : 0 ≤ (169 / 500 : ℝ) * h)
  change (169 / 500 : ℝ) * h * (147 / 200 : ℝ) ^ (p - 17 / 4) <
    (1 / cyclicConstant p) / (3 * a ^ 2) * f x
  dsimp only [c, f, y] at hmid
  nlinarith only [hleft, hanchor, hmid, hmodel]

end HlawkaSchatten.AboveExponent.UpperRay
