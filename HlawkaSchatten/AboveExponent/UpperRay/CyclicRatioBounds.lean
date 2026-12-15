module

public import HlawkaSchatten.DiagonalConstruction.Cyclic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The norm-ratio bounds used to exclude the upper parameter branch in Appendix Q6. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem cyclicA_le_three_root_mul {p t : ℝ} (hp : 0 < p) (ht : 1 ≤ t) :
    cyclicA p t ≤ (3 : ℝ) ^ (1 / p) * t := by
  have ht0 : 0 ≤ t := by linarith
  have hright : 0 ≤ (3 : ℝ) ^ (1 / p) * t := by positivity
  apply (Real.rpow_le_rpow_iff (cyclicA_pos ht0).le hright hp).mp
  rw [cyclicA_rpow hp ht0,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / p)) ht0,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    show (1 / p) * p = 1 by field_simp [hp.ne'], Real.rpow_one]
  have htPower := Real.one_le_rpow ht hp.le
  nlinarith only [htPower]

theorem cyclic_t_over_A_lower {p t : ℝ} (hp : 0 < p) (ht : 1 ≤ t) :
    (3 : ℝ) ^ (-(1 / p)) ≤ t / cyclicA p t := by
  have ht0 : 0 ≤ t := by linarith
  have hA := cyclicA_pos (p := p) ht0
  have hR : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hbound := cyclicA_le_three_root_mul hp ht
  have hquot : cyclicA p t / (3 : ℝ) ^ (1 / p) ≤ t :=
    (div_le_iff₀ hR).mpr (by nlinarith only [hbound])
  apply (le_div_iff₀ hA).mpr
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  convert hquot using 1 <;> ring

theorem cyclicB_ge_two {p : ℝ} (hp : 0 < p) (t : ℝ) :
    2 ≤ cyclicB p t := by
  apply (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 2) (cyclicB_nonneg p t) hp).mp
  rw [cyclicB_rpow hp]
  have hn := Real.rpow_nonneg (abs_nonneg (1 - t)) p
  nlinarith only [hn]

theorem cyclic_pair_ratio_le_half {p t : ℝ} (hp : 0 < p)
    (ht0 : 1 ≤ t) (ht1 : t ≤ 2) :
    0 ≤ (t - 1) / cyclicB p t ∧ (t - 1) / cyclicB p t ≤ (1 / 2 : ℝ) := by
  have hB := cyclicB_ge_two hp t
  have hBpos : 0 < cyclicB p t := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr ht0) hBpos.le
  · apply (div_le_iff₀ hBpos).mpr
    nlinarith only [hB, ht1]

end HlawkaSchatten.AboveExponent.UpperRay
