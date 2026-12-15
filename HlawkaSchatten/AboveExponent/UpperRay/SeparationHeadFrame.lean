/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHeavyExclusion
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationAlignedFrame
/-! # Original Q4 heavy separation in the compatible positive-total frame -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_head_gt069 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (69 / 100 : ℝ) < (3 : ℝ) ^ (-(1 / p)) := by
  have hp0 : 0 < p := by linarith only [hp]
  have he : 1 / p ≤ (4 / 17 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith only [hp])
  have hr := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he).trans
    separation_three_root_anchor
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← one_div]
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)).mpr
    (by nlinarith only [hr])

theorem separation_two_heavy_distinct_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i j m : Fin 3) (hij : i ≠ j)
    (hi : (69 / 100 : ℝ) ≤ |X.pairUnit i m|)
    (hj : (69 / 100 : ℝ) ≤ |X.pairUnit j m|)
    (hh : (3 : ℝ) ^ (-(1 / p)) ≤ max |X.pairUnit i m| |X.pairUnit j m|) : False := by
  have hc : ∃ k : Fin 3, (i = projectionNext k ∧ j = projectionPrev k) ∨
      (i = projectionPrev k ∧ j = projectionNext k) := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  rcases hc with ⟨k, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact separation_two_heavy_impossible hp X k m hi hj hh
  · exact separation_two_heavy_impossible hp X k m hj hi (by simpa only [max_comm] using hh)

theorem separation_dominant_frame_heads {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hpos : ∀ m, 0 < X.pairUnit m m)
    (hdom : ∀ i m, |X.pairUnit i m| ≤ X.pairUnit m m) :
    (∀ i, (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit i i) ∧
      ∀ i m, i ≠ m → |X.pairUnit i m| < (69 / 100 : ℝ) := by
  have ha := separation_head_gt069 hp
  have hhead (i : Fin 3) : (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit i i := by
    obtain ⟨m, hm⟩ := separation_heavy_coordinate_exists (by linarith only [hp]) X i
    by_cases hmi : m = i
    · subst m
      simpa only [abs_of_pos (hpos i)] using hm
    · have hdm : (3 : ℝ) ^ (-(1 / p)) ≤ |X.pairUnit m m| := by
        rw [abs_of_pos (hpos m)]
        exact hm.trans (hdom i m)
      exact (separation_two_heavy_distinct_impossible hp X i m m (Ne.symm hmi)
        (ha.le.trans hm) (ha.le.trans hdm) (hm.trans (le_max_left _ _))).elim
  refine ⟨hhead, ?_⟩
  intro i m him
  by_contra hbad
  have hdm : (3 : ℝ) ^ (-(1 / p)) ≤ |X.pairUnit m m| := by
    rw [abs_of_pos (hpos m)]
    exact hhead m
  exact separation_two_heavy_distinct_impossible hp X i m m him (le_of_not_gt hbad)
    (ha.le.trans hdm) (hdm.trans (le_max_right _ _))

theorem separation_exists_head_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧ (∀ m, Y.HasColumnLabel m m) ∧
      (∀ i, (3 : ℝ) ^ (-(1 / p)) ≤ Y.pairUnit i i) ∧
      ∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ) := by
  obtain ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hd, hdom⟩ := separation_exists_aligned_dominant hp X
  have hf := separation_dominant_frame_heads hp Y hd hdom
  exact ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hf.1, hf.2⟩

end HlawkaSchatten.AboveExponent.UpperRay
