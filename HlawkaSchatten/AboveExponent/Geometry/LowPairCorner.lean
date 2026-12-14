/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.SharpReindex
public import HlawkaSchatten.AboveExponent.Geometry.ActualShortCornerExclusion
public import HlawkaSchatten.AboveExponent.Geometry.PositiveColumnExclusion

/-!
# Every original low input pair is outside the short corner

A proved simultaneous permutation selects a D short column and then
uses the same actual corner theorem. Norms and signed labels are
transported explicitly; no input exchange premise is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Every complementary actual input-length sum exceeds the original .16 low corner cutoff. -/
theorem SharpTriple.low_complementary_input_sum_gt {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (X : SharpTriple p)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal X.inputs m)
    (hlabel : ∀ m : Fin 3, X.HasColumnLabel m m)
    (hhead : ∀ m : Fin 3, X.IsTColumn m m → stationarityTotal X.inputs m < X.pairUnit m m)
    (i : Fin 3) :
    (4 / 25 : ℝ) < lpNorm p (X.inputs (projectionNext i)) + lpNorm p (X.inputs (projectionPrev i)) := by
  classical
  have hatmost := X.at_most_one_t_column hp hw hlabel
  have hchoose : ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ X.IsDColumn (e 1) (e 1) := by
    let e0 : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have he0 : e0 0 = i := by simp only [e0, Equiv.swap_apply_left]
    rcases hlabel (e0 1) with hd | ht
    · exact ⟨e0, he0, hd⟩
    · have hd2 : X.IsDColumn (e0 2) (e0 2) := by
        rcases hlabel (e0 2) with hd2 | ht2
        · exact hd2
        · have he := e0.injective (hatmost (e0 1) (e0 2) ht ht2)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) he)
      refine ⟨(Equiv.swap (1 : Fin 3) 2).trans e0, ?_, ?_⟩
      · have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        simpa only [Equiv.trans_apply, hs0] using he0
      · simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using hd2
  obtain ⟨e, he0, heD⟩ := hchoose
  obtain ⟨Y, hYi, hYn, hYb, hYp, hYt, hYD, hYT⟩ := X.exists_reindexed e
  have hyw (m : Fin 3) : 0 < stationarityTotal Y.inputs m := by
    rw [hYt]
    exact hw (e m)
  have hyl (m : Fin 3) : Y.HasColumnLabel m m := by
    rcases hlabel (e m) with hd | ht
    · exact Or.inl ((hYD m m).mpr hd)
    · exact Or.inr ((hYT m m).mpr ht)
  have hyh (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    rw [hYt, hYp]
    exact hhead (e m) ((hYT m m).mp ht)
  have hyD : Y.IsDColumn 1 1 := (hYD 1 1).mpr heD
  have hsmall : (4 / 25 : ℝ) < lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2) := by
    rcases hyl 0 with hd0 | ht0
    · rcases hyl 2 with hd2 | ht2
      · exact Y.short_pair_gt_four_twenty_fifths hp hp3 false false hyw hd0 (by simp)
          hyD hd2 (by simp) (by simp)
      · exact Y.short_pair_gt_four_twenty_fifths hp hp3 false true hyw hd0 (by simp)
          hyD ht2 (fun _ => hyh 2 ht2) (by simp)
    · rcases hyl 2 with hd2 | ht2
      · exact Y.short_pair_gt_four_twenty_fifths hp hp3 true false hyw ht0 (fun _ => hyh 0 ht0)
          hyD hd2 (by simp) (fun _ => rfl)
      · have he := Y.at_most_one_t_column hp hyw hyl 0 2 ht0 ht2
        exact False.elim ((by decide : (0 : Fin 3) ≠ 2) he)
  have hsum : (∑ j : Fin 3, lpNorm p (Y.inputs j)) = ∑ j : Fin 3, lpNorm p (X.inputs j) := by
    simp_rw [hYn]
    exact Equiv.sum_comp e (fun j => lpNorm p (X.inputs j))
  have hn0 : lpNorm p (Y.inputs 0) = lpNorm p (X.inputs i) := by rw [hYn, he0]
  have hcyc : (∑ j : Fin 3, lpNorm p (X.inputs j)) = lpNorm p (X.inputs i) +
      lpNorm p (X.inputs (projectionNext i)) + lpNorm p (X.inputs (projectionPrev i)) := by
    fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
  simp only [Fin.sum_univ_three] at hsum hcyc
  linarith only [hsmall, hsum, hcyc, hn0]

end HlawkaSchatten.AboveExponent
