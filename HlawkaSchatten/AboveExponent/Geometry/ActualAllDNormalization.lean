/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.AlignedLabels
public import HlawkaSchatten.AboveExponent.Geometry.MainExceptionalColumnExclusion

/-! # Actual all-negative-column normalization

Signed coordinate permutations retain every actual input and pair length.
The completed exceptional-column exclusion supplies the physical signs
and positive pair heads on the entire original finite interval.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem SharpTriple.exists_all_d_normalization {p : ℝ}
    (hp : criticalExponent < p) (hpTop : p ≤ 17 / 4) (X : SharpTriple p) :
    ∃ Y : SharpTriple p,
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) =
        lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.IsDColumn m m) ∧
      (∀ i, Y.inputs i i ≤ 0) ∧
      (∀ i m, m ≠ i → 0 ≤ Y.inputs i m) ∧
      ∀ i, 0 < stationarityPair Y.inputs i i := by
  obtain ⟨_e, _sgn, Y, _hs, _hinput, hn, hpair, _htotal, hw, hlabel, hhead⟩ :=
    X.exists_aligned_column_labels hp
  have hD := Y.all_d_columns_through_seventeen_fourths hp hpTop hw hlabel hhead
  refine ⟨Y, hn, hpair, hw, hD, ?_, ?_, ?_⟩
  · intro i
    exact (hD i).1.le
  · intro i m hmi
    exact ((hD m).2 i hmi.symm).le
  · intro i
    change 0 < stationarityTotal Y.inputs i - Y.inputs i i
    linarith only [hw i, (hD i).1]

end HlawkaSchatten.AboveExponent
