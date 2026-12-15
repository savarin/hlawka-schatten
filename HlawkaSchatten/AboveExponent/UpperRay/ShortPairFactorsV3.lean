module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairRatioV3
public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairHeadProfileV3

/-! Exact original short-pair coefficient factorization before continuous convexity. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def shortPairBudget (R : ℝ) : ℝ :=
  pairFirstBase R (shortPairHeadFloor R) + pairSecondBase R (shortPairHeadFloor R)

theorem short_pair_first_factor {R : ℝ} (hR : R ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) :
    pairFirstBase R (shortPairHeadFloor R) = (4 / 17 : ℝ) * shortPairRatio R *
      shortPairHeadBase R ^ (-(13 / 34 : ℝ)) := by
  let q : ℝ := shortPairHeadBase R
  have hq : 0 < q := shortPairHeadBase_pos hR
  have hR0 : 0 < R := by linarith only [hR.1]
  have hd : R - (3 / 20 : ℝ) ≠ 0 :=
    (show (0 : ℝ) < R - 3 / 20 by linarith only [hR.1]).ne'
  have hb : (shortPairHeadFloor R) ^ (13 / 8 : ℝ) = q ^ (13 / 34 : ℝ) := by
    unfold shortPairHeadFloor
    change (q ^ (4 / 17 : ℝ)) ^ (13 / 8 : ℝ) = _
    rw [← Real.rpow_mul hq.le]
    congr 1
    norm_num
  have hneg : q ^ (-(13 / 34 : ℝ)) = 1 / q ^ (13 / 34 : ℝ) := by
    rw [Real.rpow_neg hq.le, one_div]
  have hpow : R ^ (17 / 4 : ℝ) = R ^ (9 / 4 : ℝ) * R ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR0]
    norm_num
  change pairFirstBase R (shortPairHeadFloor R) = (4 / 17 : ℝ) * shortPairRatio R * q ^ (-(13 / 34 : ℝ))
  unfold pairFirstBase
  rw [hb, hneg]
  unfold shortPairRatio
  rw [hpow]
  have hqp : q ^ (13 / 34 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  field_simp [hR0.ne', hd, hqp] <;> ring

theorem short_pair_second_factor {R : ℝ} (hR : R ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) :
    pairSecondBase R (shortPairHeadFloor R) = (13 / 4 : ℝ) * (3 / 20 : ℝ) ^ (13 / 4 : ℝ) *
      R ^ (13 / 4 : ℝ) * shortPairHeadBase R ^ (-(13 / 17 : ℝ)) := by
  let q : ℝ := shortPairHeadBase R
  have hq : 0 < q := shortPairHeadBase_pos hR
  have hR0 : 0 < R := by linarith only [hR.1]
  have hB : 0 < shortPairHeadFloor R := Real.rpow_pos_of_pos hq _
  have hb : (shortPairHeadFloor R) ^ (13 / 4 : ℝ) = q ^ (13 / 17 : ℝ) := by
    unfold shortPairHeadFloor
    change (q ^ (4 / 17 : ℝ)) ^ (13 / 4 : ℝ) = _
    rw [← Real.rpow_mul hq.le]
    congr 1
    norm_num
  have hneg : q ^ (-(13 / 17 : ℝ)) = 1 / q ^ (13 / 17 : ℝ) := by
    rw [Real.rpow_neg hq.le, one_div]
  change pairSecondBase R (shortPairHeadFloor R) = (13 / 4 : ℝ) * (3 / 20 : ℝ) ^ (13 / 4 : ℝ) *
    R ^ (13 / 4 : ℝ) * q ^ (-(13 / 17 : ℝ))
  unfold pairSecondBase
  rw [Real.div_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) hR0.le) hB.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 20) hR0.le, hb, hneg]
  ring

theorem short_pair_budget_factors {R : ℝ} (hR : R ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) :
    shortPairBudget R = (4 / 17 : ℝ) * shortPairRatio R * shortPairHeadBase R ^ (-(13 / 34 : ℝ)) +
      (13 / 4 : ℝ) * (3 / 20 : ℝ) ^ (13 / 4 : ℝ) * R ^ (13 / 4 : ℝ) *
        shortPairHeadBase R ^ (-(13 / 17 : ℝ)) := by
  unfold shortPairBudget
  rw [short_pair_first_factor hR, short_pair_second_factor hR]

end HlawkaSchatten.AboveExponent.UpperRay
