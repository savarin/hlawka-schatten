module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicSlopeReserve
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicSlopeNumeratorV2
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicSlopeAnchor

/-! The actual fixed .70 cyclic cost has negative slope on the whole closed upper ray. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem cyclic_seventy_numerator_lt_reciprocal {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    3 * (3 : ℝ) ^ (-(1 / p)) *
      ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
          cyclicA p (7 / 10 : ℝ) ^ (p - 1) + 2 * (3 / 20 : ℝ) ^ (p - 1)) <
        1 / cyclicConstant p := by
  have hp0 : 0 < p := by linarith
  let N0 : ℝ := 3 * (3 : ℝ) ^ (-(4 / 17 : ℝ)) *
    ((683 / 500 : ℝ) * (7 / 10 : ℝ) ^ (13 / 4 : ℝ) /
      (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) +
        2 * (3 / 20 : ℝ) ^ (13 / 4 : ℝ))
  let H : ℝ := ((17 / 4 : ℝ) / p) * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4))
  have hN0 : 0 < N0 := by dsimp only [N0]; positivity
  have hH : 0 < H := mul_pos (div_pos (by norm_num) hp0) (Real.exp_pos _)
  have hanchor : (113 / 100 : ℝ) * N0 < (317 / 500 : ℝ) := by
    have hh := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 317 / 500)).mp fixed_cyclic_slope_reserve
    dsimp only [N0]
    nlinarith only [hh]
  calc
    _ ≤ N0 * Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p) +
        Real.log (7 / 10 : ℝ) * (p - 17 / 4)) := cyclic_seventy_slope_numerator_growth hp
    _ < N0 * ((113 / 100 : ℝ) * ((17 / 4 : ℝ) / p) *
        Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4))) :=
      mul_lt_mul_of_pos_left (cyclic_slope_exponential_reserve hp) hN0
    _ = ((113 / 100 : ℝ) * N0) * H := by dsimp only [H]; ring
    _ < (317 / 500 : ℝ) * H := mul_lt_mul_of_pos_right hanchor hH
    _ ≤ 1 / cyclicConstant p := by
      have hh := cyclic_reciprocal_lower_rate hp
      dsimp only [H]
      convert hh using 1 <;> ring

theorem cyclicCostSlope_seventy_neg {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    cyclicCostSlope p (1 / cyclicConstant p) (7 / 10 : ℝ) < 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hB := cyclicB_ge_two hp0 (7 / 10 : ℝ)
  have hBpos : 0 < cyclicB p (7 / 10 : ℝ) := by linarith
  have hratio : (3 / 10 : ℝ) / cyclicB p (7 / 10 : ℝ) ≤ (3 / 20 : ℝ) := by
    apply (div_le_iff₀ hBpos).mpr
    nlinarith only [hB]
  have hpow := Real.rpow_le_rpow
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) hBpos.le) hratio
    (by linarith : 0 ≤ p - 1)
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3 / 10) hBpos.le] at hpow
  have hgrad := powerGradient_nonnegative_eq (p := p) hp1 (by norm_num : (0 : ℝ) ≤ 3 / 10)
  have hpair : 2 * powerGradient p (1 - (7 / 10 : ℝ)) /
      cyclicB p (7 / 10 : ℝ) ^ (p - 1) ≤ 2 * (3 / 20 : ℝ) ^ (p - 1) := by
    rw [show 1 - (7 / 10 : ℝ) = (3 / 10 : ℝ) by norm_num, hgrad]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
  have hroot : (3 : ℝ) ^ (-(1 / p)) * (3 : ℝ) ^ (1 / p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show -(1 / p) + 1 / p = 0 by ring, Real.rpow_zero]
  have hscale : 0 < 3 * (3 : ℝ) ^ (-(1 / p)) := by positivity
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add_left hpair ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
      cyclicA p (7 / 10 : ℝ) ^ (p - 1))) hscale.le
  have hsum' : 3 * (3 : ℝ) ^ (-(1 / p)) *
      ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
        cyclicA p (7 / 10 : ℝ) ^ (p - 1) +
        2 * powerGradient p (1 - (7 / 10 : ℝ)) / cyclicB p (7 / 10 : ℝ) ^ (p - 1)) ≤
      3 * (3 : ℝ) ^ (-(1 / p)) *
        ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
          cyclicA p (7 / 10 : ℝ) ^ (p - 1) + 2 * (3 / 20 : ℝ) ^ (p - 1)) := by
    simpa only [add_comm] using hsum
  have hlt := hsum'.trans_lt (cyclic_seventy_numerator_lt_reciprocal hp)
  have he : 3 * (3 : ℝ) ^ (-(1 / p)) * cyclicCostSlope p (1 / cyclicConstant p) (7 / 10 : ℝ) =
      3 * (3 : ℝ) ^ (-(1 / p)) *
        ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
          cyclicA p (7 / 10 : ℝ) ^ (p - 1) +
          2 * powerGradient p (1 - (7 / 10 : ℝ)) / cyclicB p (7 / 10 : ℝ) ^ (p - 1)) -
        1 / cyclicConstant p := by
    unfold cyclicCostSlope
    calc
      _ = 3 * (3 : ℝ) ^ (-(1 / p)) *
          ((2 - 1 / cyclicConstant p) * (7 / 10 : ℝ) ^ (p - 1) /
            cyclicA p (7 / 10 : ℝ) ^ (p - 1) +
            2 * powerGradient p (1 - (7 / 10 : ℝ)) / cyclicB p (7 / 10 : ℝ) ^ (p - 1)) -
          (1 / cyclicConstant p) * ((3 : ℝ) ^ (-(1 / p)) * (3 : ℝ) ^ (1 / p)) := by ring
      _ = _ := by rw [hroot, mul_one]
  have hneg : 3 * (3 : ℝ) ^ (-(1 / p)) * cyclicCostSlope p (1 / cyclicConstant p) (7 / 10 : ℝ) < 0 := by
    rw [he]
    linarith only [hlt]
  by_contra hbad
  have hn := mul_nonneg hscale.le (le_of_not_gt hbad)
  linarith only [hneg, hn]

end HlawkaSchatten.AboveExponent.UpperRay
