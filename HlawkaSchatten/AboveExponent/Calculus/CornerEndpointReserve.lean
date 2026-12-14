/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.CornerPowerTools

/-!
# The original long T endpoint has a strict length reserve

Bernoulli pays the original product comparison throughout the closed
short-length interval; no derivative of a fractional power is required.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original long T endpoint product is strictly above one on the full short corner. -/
theorem corner_endpoint_root_reserve {p R a W : ℝ} (hp : (8 / 3 : ℝ) ≤ p)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (hW : W ∈ Set.Ico (0 : ℝ) R)
    (ha : 1 + R / 2 < a + R) :
    1 < (a + R) * (1 - W) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hbase : 0 < 1 + R / 2 := by linarith only [hR.1]
  have hAR : 0 < a + R := hbase.trans ha
  have hRW : 0 < 1 - W := by linarith only [hW.2, hR.2]
  have hR1 : 0 < 1 - R := by linarith only [hR.2]
  have hber := corner_rpow_deficit (by linarith only [hp] : 1 ≤ p) hbase.le
  have hweighted := mul_nonneg (sub_nonneg.mpr hp) hR.1.le
  have hpower : 1 + (4 / 3 : ℝ) * R ≤ (1 + R / 2) ^ p := by
    nlinarith only [hber, hweighted]
  have hproduct := mul_le_mul_of_nonneg_right hpower hR1.le
  have hstrict := mul_pos hR.1 (show 0 < 1 - 4 * R by linarith only [hR.2])
  have hreserve : 1 < (1 + R / 2) ^ p * (1 - R) := by
    nlinarith only [hproduct, hstrict]
  have hab := Real.rpow_le_rpow hbase.le ha.le hp0.le
  have hcost := mul_le_mul hab (show 1 - R ≤ 1 - W by linarith only [hW.2]) hR1.le
    (Real.rpow_pos_of_pos hAR p).le
  have hfull : 1 < (a + R) ^ p * (1 - W) := hreserve.trans_le hcost
  let L := (1 - W) ^ (1 / p)
  have hL : 0 < L := Real.rpow_pos_of_pos hRW _
  have hLp : L ^ p = 1 - W := by
    dsimp only [L]
    rw [← Real.rpow_mul hRW.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  by_contra hn
  have hbound := Real.rpow_le_rpow (mul_pos hAR hL).le (le_of_not_gt hn) hp0.le
  rw [Real.mul_rpow hAR.le hL.le, hLp, Real.one_rpow] at hbound
  exact (not_lt_of_ge hbound) hfull

end HlawkaSchatten.AboveExponent
