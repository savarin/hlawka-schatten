/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.SharpReindex
public import HlawkaSchatten.AboveExponent.Geometry.HighShortPairGuard
public import HlawkaSchatten.AboveExponent.Geometry.LowPairCorner

/-! # Original complementary input-length guard throughout the finite interval -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- No absolute length floor is assumed in the original DDD corner guard. -/
theorem SharpTriple.ddd_complementary_input_sum_gt {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ 17/4) (Y : SharpTriple p)
    (hw : ∀ m,0 < stationarityTotal Y.inputs m) (hD : ∀ m,Y.IsDColumn m m) (i : Fin 3) :
    (4/25:ℝ) < lpNorm p (Y.inputs (projectionNext i))+lpNorm p (Y.inputs (projectionPrev i)) := by
  by_cases hp3 : p ≤ 3
  · have hlabel (m : Fin 3) : Y.HasColumnLabel m m := Or.inl (hD m)
    have hhead (m : Fin 3) (ht : Y.IsTColumn m m) :
        stationarityTotal Y.inputs m < Y.pairUnit m m := by
      have hn := (hD m).1
      have hh := ht.1 m
      exact False.elim ((not_lt_of_ge hn.le) hh)
    exact Y.low_complementary_input_sum_gt hp hp3 hw hlabel hhead i
  · exact Y.high_complementary_input_sum_gt hp (le_of_not_ge hp3) hp4 i

/-- The literal three-entry order is selected by one actual simultaneous permutation. -/
theorem three_norms_ordered_permutation (n : Fin 3 → ℝ) :
    ∃ e : Equiv.Perm (Fin 3),n (e 2) ≤ n (e 1) ∧ n (e 1) ≤ n (e 0) := by
  by_cases h01 : n 1 ≤ n 0
  · by_cases h12 : n 2 ≤ n 1
    · exact ⟨Equiv.refl _,h12,h01⟩
    · by_cases h02 : n 2 ≤ n 0
      · refine ⟨Equiv.swap 1 2,?_,?_⟩
        · simpa only [Equiv.swap_apply_right,Equiv.swap_apply_left] using (le_of_not_ge h12)
        · simpa [Equiv.swap_apply_def] using h02
      · refine ⟨(Equiv.swap (0:Fin 3) 2).trans (Equiv.swap 0 1),?_,?_⟩
        all_goals norm_num [Equiv.trans_apply,Equiv.swap_apply_def] <;> linarith only [h01,h02]
  · by_cases h02 : n 2 ≤ n 0
    · refine ⟨Equiv.swap 0 1,?_,?_⟩
      · simpa [Equiv.swap_apply_def] using h02
      · simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using (le_of_not_ge h01)
    · by_cases h12 : n 2 ≤ n 1
      · refine ⟨(Equiv.swap (0:Fin 3) 1).trans (Equiv.swap 0 2),?_,?_⟩
        all_goals norm_num [Equiv.trans_apply,Equiv.swap_apply_def] <;> linarith only [h02,h12]
      · refine ⟨Equiv.swap 0 2,?_,?_⟩
        · simpa [Equiv.swap_apply_def] using (le_of_not_ge h01)
        · simpa [Equiv.swap_apply_def] using (le_of_not_ge h12)

end HlawkaSchatten.AboveExponent
