/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.LowPairCorner

/-!
# The original actual low one-T length domain

The two D labels are ordered by a proved simultaneous permutation.
The distinguished T member and every own norm remain actual. The .38
bound here is relative drift, not the later absolute length floor.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Every original one-T sharp triple supplies the exact ordered low length domain. -/
theorem SharpTriple.exists_low_one_t_ordered_domain {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (X : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal X.inputs m)
    (hT : X.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → X.IsDColumn m m)
    (hhead : stationarityTotal X.inputs k < X.pairUnit k k) :
    ∃ (e : Equiv.Perm (Fin 3)) (Y : SharpTriple p), e 2 = k ∧
      (∀ i m, Y.inputs i m = X.inputs (e i) (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs (e i))) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs (e i))) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      Y.IsDColumn 0 0 ∧ Y.IsDColumn 1 1 ∧ Y.IsTColumn 2 2 ∧
      stationarityTotal Y.inputs 2 < Y.pairUnit 2 2 ∧
      lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0) ∧
      (∀ i, lpNorm p (Y.inputs i) ∈ Set.Ioc (0 : ℝ) 1) ∧
      1 < (∑ i, lpNorm p (Y.inputs i)) ∧
      (∀ i, (4 / 25 : ℝ) < lpNorm p (Y.inputs (projectionNext i)) +
        lpNorm p (Y.inputs (projectionPrev i))) ∧
      (∀ i, (19 / 50 : ℝ) * ((∑ j, lpNorm p (Y.inputs j)) - 1 - lpNorm p (Y.inputs i)) <
        lpNorm p (Y.inputs i)) := by
  classical
  have hchoose : ∃ e : Equiv.Perm (Fin 3), e 2 = k ∧
      lpNorm p (X.inputs (e 1)) ≤ lpNorm p (X.inputs (e 0)) := by
    let e0 : Equiv.Perm (Fin 3) := Equiv.swap 2 k
    have he2 : e0 2 = k := by simp only [e0, Equiv.swap_apply_left]
    rcases le_total (lpNorm p (X.inputs (e0 1))) (lpNorm p (X.inputs (e0 0))) with hh | hh
    · exact ⟨e0, he2, hh⟩
    · refine ⟨(Equiv.swap (0 : Fin 3) 1).trans e0, ?_, ?_⟩
      · have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
        simpa only [Equiv.trans_apply, hs2] using he2
      · simpa only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hh
  obtain ⟨e, he2, horder⟩ := hchoose
  obtain ⟨Y, hYi, hYn, hYb, hYp, hYt, hYD, hYT⟩ := X.exists_reindexed e
  have hne (i : Fin 3) (hi : i ≠ 2) : e i ≠ k := by
    intro hh
    exact hi (e.injective (hh.trans he2.symm))
  have hyD (i : Fin 3) (hi : i ≠ 2) : Y.IsDColumn i i :=
    (hYD i i).mpr (hD (e i) (hne i hi))
  have hyT : Y.IsTColumn 2 2 := by
    apply (hYT 2 2).mpr
    simpa only [he2] using hT
  have hyw (m : Fin 3) : 0 < stationarityTotal Y.inputs m := by rw [hYt]; exact hw (e m)
  have hyh : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2 := by
    rw [hYt, hYp, he2]
    exact hhead
  have hyl (m : Fin 3) : Y.HasColumnLabel m m := by
    by_cases hm : m = 2
    · subst m
      exact Or.inr hyT
    · exact Or.inl (hyD m hm)
  have hyhAll (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    by_cases hm : m = 2
    · subst m
      exact hyh
    · have hd := (hyD m hm).1
      have htpos := ht.1 m
      linarith only [hd, htpos]
  have hn : ∀ i, lpNorm p (Y.inputs i) ∈ Set.Ioc (0 : ℝ) 1 :=
    fun i => ⟨Y.input_pos i, Y.input_le_one i⟩
  have hsum : 1 < (∑ i : Fin 3, lpNorm p (Y.inputs i)) := by
    simpa only [Fin.sum_univ_three, inputSizeSum] using Y.input_sum_gt_one
  have hyorder : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0) := by
    rw [hYn 1, hYn 0]
    exact horder
  refine ⟨e, Y, he2, hYi, hYn, hYb, hyw, hyD 0 (by decide), hyD 1 (by decide), hyT, hyh,
    hyorder, hn, hsum, ?_, ?_⟩
  · exact fun i => Y.low_complementary_input_sum_gt hp hp3 hyw hyl hyhAll i
  · exact fun i => Y.input_length_drift_38 hp (by linarith only [hp3]) i

end HlawkaSchatten.AboveExponent
