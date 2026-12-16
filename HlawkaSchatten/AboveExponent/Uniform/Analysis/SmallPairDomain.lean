/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical

/-! The actual small-pair reference lies in its chart, and q is bounded above before pricing J. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

structure SmallPairDomain (p r : ℝ) : Prop where
  q_positive : 0 < (3 / 10 : ℝ) / largePairB p (3 / 10)
  q_upper : (3 / 10 : ℝ) / largePairB p (3 / 10) ≤ 61 / 200
  reference : (2 : ℝ) ^ (1 / p) * r ≤ (3 / 10 : ℝ) / largePairB p (3 / 10)

theorem small_pair_domain_of_bounds {p r b kh B : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hk : (2 : ℝ) ^ (1 / p) ≤ kh) (hguard : kh * b < 3 / 10)
    (hB : B ≤ largePairB p (3 / 10)) (hq : (3 / 10 : ℝ) < (61 / 200) * B) :
    SmallPairDomain p r := by
  have hactualB := largePairB_pos hp (by norm_num : (0 : ℝ) < 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 1)
  have hk0 : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hkh0 : 0 ≤ kh := hk0.le.trans hk
  have hkr : (2 : ℝ) ^ (1 / p) * r < 3 / 10 :=
    (mul_le_mul hk hrb hr hkh0).trans_lt hguard
  have hB1 : largePairB p (3 / 10) ≤ 1 := by
    apply Real.rpow_le_one
    · have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 10)
        (by norm_num : (3 / 10 : ℝ) < 1) hp
      linarith only [h]
    · have h := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) p
      linarith only [h]
    · exact (one_div_pos.mpr hp).le
  have hqcap : (3 / 10 : ℝ) / largePairB p (3 / 10) ≤ 61 / 200 := by
    apply (div_le_iff₀ hactualB).mpr
    nlinarith only [hB, hq]
  have hqLower : (3 / 10 : ℝ) ≤ (3 / 10 : ℝ) / largePairB p (3 / 10) := by
    apply (le_div_iff₀ hactualB).mpr
    nlinarith only [hB1]
  exact ⟨div_pos (by norm_num) hactualB, hqcap, hkr.le.trans hqLower⟩

end HlawkaSchatten.AboveExponent.Uniform
