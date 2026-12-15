module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryPowerSegments

/-! Exact original column-break and M0 endpoint fence semantics. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def entryColumnBreak (X : ℝ) : ℝ := (1 - X ^ (4 / 17 : ℝ)) / (57 / 100 : ℝ)

theorem entry_column_break_nonneg {X : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) : 0 ≤ entryColumnBreak X := by
  have h := Real.rpow_le_rpow hX.1 hX.2 (by norm_num : (0 : ℝ) ≤ 4 / 17)
  rw [Real.one_rpow] at h
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

theorem entry_column_break_power_upper {X L ZU PU : ℝ} (hX : X ∈ Icc (0 : ℝ) 1)
    (hL : L ≤ X ^ (4 / 17 : ℝ)) (hZU : (1 - L) / (57 / 100 : ℝ) ≤ ZU)
    (hpower : ZU ^ (13 / 4 : ℝ) ≤ PU) : entryColumnBreak X ^ (13 / 4 : ℝ) ≤ PU := by
  have hcap : entryColumnBreak X ≤ ZU := by
    dsimp only [entryColumnBreak]
    linarith only [hL, hZU]
  exact (Real.rpow_le_rpow (entry_column_break_nonneg hX) hcap (by norm_num)).trans hpower

theorem entry_M0_lower_of_fences {Y Z T YL ZL TU : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hT : 0 ≤ T) (hYL : 0 < YL) (hZL : 0 < ZL)
    (hpowerY : YL ≤ Y ^ (13 / 4 : ℝ)) (hpowerZ : ZL ≤ Z ^ (13 / 4 : ℝ))
    (hpowerT : T ^ (13 / 4 : ℝ) ≤ TU)
    (hcompare : (39 / 25 : ℝ) * TU / YL + TU / ZL ≤ 1) :
    T ≤ ((39 / 25 : ℝ) / Y ^ (13 / 4 : ℝ) + 1 / Z ^ (13 / 4 : ℝ)) ^ (-(4 / 13 : ℝ)) := by
  let B := (39 / 25 : ℝ) / Y ^ (13 / 4 : ℝ) + 1 / Z ^ (13 / 4 : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hY0 := div_le_div_of_nonneg_left
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 39 / 25) (Real.rpow_nonneg hT (13 / 4 : ℝ))) hYL hpowerY
  have hY1 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpowerT (by norm_num : (0 : ℝ) ≤ 39 / 25)) hYL.le
  have hZ0 := div_le_div_of_nonneg_left (Real.rpow_nonneg hT (13 / 4 : ℝ)) hZL hpowerZ
  have hZ1 := div_le_div_of_nonneg_right hpowerT hZL.le
  have hYbound := hY0.trans hY1
  have hZbound := hZ0.trans hZ1
  have hsum : B * T ^ (13 / 4 : ℝ) ≤ 1 := by
    dsimp only [B]
    simp only [div_eq_mul_inv] at hYbound hZbound hcompare ⊢
    nlinarith only [hYbound, hZbound, hcompare]
  apply (Real.rpow_le_rpow_iff hT (Real.rpow_nonneg hB.le _) (by norm_num : (0 : ℝ) < 13 / 4)).mp
  change T ^ (13 / 4 : ℝ) ≤ (B ^ (-(4 / 13 : ℝ))) ^ (13 / 4 : ℝ)
  rw [← Real.rpow_mul hB.le]
  norm_num only [show (-(4 / 13 : ℝ)) * (13 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [← one_div]
  exact (le_div_iff₀ hB).mpr (by linarith only [hsum])

end HlawkaSchatten.AboveExponent.UpperRay
