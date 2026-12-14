/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ActualCornerNegativeLong
public import HlawkaSchatten.AboveExponent.Geometry.ActualCornerPositiveLong
public import HlawkaSchatten.AboveExponent.Geometry.ActualShortSharpAngular
public import HlawkaSchatten.AboveExponent.Calculus.CornerNecessaryError
public import HlawkaSchatten.AboveExponent.Calculus.CornerOriginalSix

/-!
# Excluding the actual original two-short-input corner

Both long-column alternatives feed the same common-row necessary
inequality. The literal six original comparisons exclude it uniformly,
without a scalar oracle or independently selected norm profile.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The original actual two-short-input corner is impossible, including all its closed boundaries. -/
theorem SharpTriple.short_pair_gt_four_twenty_fifths {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isLongT isT : Bool)
    (hw : ∀ i : Fin 3, 0 < stationarityTotal Y.inputs i)
    (hkind0 : if isLongT then Y.IsTColumn 0 0 else Y.IsDColumn 0 0)
    (hhead0 : isLongT = true → stationarityTotal Y.inputs 0 < Y.pairUnit 0 0)
    (hD1 : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hone : isLongT = true → isT = false) :
    (4 / 25 : ℝ) < lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2) := by
  by_contra hn
  have hR : lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ) := le_of_not_gt hn
  let s := p - 1
  let a := lpNorm p (Y.inputs 0)
  let R := lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2)
  let Q := Y.shortCornerSize isT
  let E := Q ^ p
  let ell := sharpReciprocal p
  have hs : 1 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hslo : (17 / 10 : ℝ) ≤ s := by dsimp only [s]; linarith only [criticalExponent_gt_65_24, hp]
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith only [hp3]
  have hsp : s + 1 = p := by dsimp only [s]; ring
  have hRpos : 0 < R := add_pos (Y.input_pos 1) (Y.input_pos 2)
  have hell := sharpReciprocal_pos_and_lt_one hp
  obtain ⟨ha92, hQ, hQhalf, hlen, hang, hupper, hER⟩ :=
    Y.actual_short_corner_bootstrap hp hp3 isT (hw 1) (hw 2) hD1 hkind hhead hR
  have hE : E ∈ Set.Ico (0 : ℝ) (1 / 2) :=
    ⟨Real.rpow_nonneg hQ p, by change Q ^ p < _; linarith only [hER, hR]⟩
  have hnecessary : 1 + (1 - E / (1 - E)) ^ (s / p) *
      (1 + (ell / (2 - ell)) * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + ell / (2 - ell) := by
    cases ht : isLongT
    · have hk0 : Y.IsDColumn 0 0 := by simpa only [ht, Bool.false_eq_true, ↓reduceIte] using hkind0
      exact Y.actual_corner_negative_long hp hp3 isT hw hk0 hD1 hkind hhead hR
    · have hk0 : Y.IsTColumn 0 0 := by simpa only [ht, ↓reduceIte] using hkind0
      have ht2 := hone ht
      have hk2 : Y.IsDColumn 2 2 := by simpa only [ht2, Bool.false_eq_true, ↓reduceIte] using hkind
      have he := Y.actual_corner_positive_long hp hp3 hw hk0 (hhead0 ht) hD1 hk2 hR
      simpa only [E, Q, ht2] using he
  have hlower := corner_necessary_error_lower hs hell hRpos.le hE
    (by simpa only [hsp] using hnecessary)
  have hsharp := (Y.actual_short_corner_sharp_angular hp hp3 isT
    (hw 1) (hw 2) hD1 hkind hhead hR).2
  have hangular : a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * R := by
    convert! hsharp using 1 <;> congr 1 <;> dsimp only [s, Q, a, R] <;> ring
  have hline := sharpReciprocal_low_line hp hp3
  have hdelta : (57 / 200 : ℝ) * (s - 171 / 100) ≤ 1 - ell := by
    dsimp only [s, ell]
    nlinarith only [hline]
  apply corner_original_six_contradiction hslo hs2 ⟨hRpos, hR⟩ ha92.le hQ hell hdelta hangular
  simpa only [hsp] using hlower

end HlawkaSchatten.AboveExponent
