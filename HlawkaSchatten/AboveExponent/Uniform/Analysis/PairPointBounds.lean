/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBase
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Actual power enclosures give both complementary-coordinate bounds used by the endpoint proof. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

structure PairPointEnclosures (p T L U B : ℝ) : Prop where
  power_lower : L ≤ T ^ p
  power_upper : T ^ p ≤ U
  upper_lt_one : U < 1
  base_positive : 0 < B
  base_lower : B ≤ largePairB p T
  base_upper : largePairB p T ≤ 1 - L / p

theorem pair_point_enclosures {p T L U B : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1)
    (hL : L ≤ T ^ p) (hU : T ^ p ≤ U) (hU1 : U < 1)
    (hB : 0 < B) (hBbound : B ≤ (1 - U) ^ (1 / p)) :
    PairPointEnclosures p T L U B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hTp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have hBLower : B ≤ largePairB p T :=
    hBbound.trans (Real.rpow_le_rpow (by linarith only [hU1])
      (sub_le_sub_left hU 1) (one_div_pos.mpr hp0).le)
  have ht := rpow_one_add_le_one_add_mul_self (s := -(T ^ p))
    (by linarith only [hTp]) (one_div_pos.mpr hp0).le ((div_le_one hp0).mpr hp)
  have ht' : largePairB p T ≤ 1 - T ^ p / p := by
    dsimp only [largePairB]
    convert ht using 1 <;> ring
  have hL' := div_le_div_of_nonneg_right hL hp0.le
  exact ⟨hL, hU, hU1, hB, hBLower, ht'.trans (by linarith only [hL'])⟩

end HlawkaSchatten.AboveExponent.Uniform
