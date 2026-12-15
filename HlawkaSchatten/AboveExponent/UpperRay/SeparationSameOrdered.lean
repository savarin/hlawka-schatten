/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameFrame
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPairFloor
/-! # Original Q4 actual ordered same-sign exclusion, on the whole closed upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- No scalar, normalization, stationary budget or pair-floor oracle remains in this actual ordered case. -/
theorem separation_same_ordered_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hother : (69 / 100 : ℝ) ≤ X.pairUnit (projectionPrev k) m)
    (horder : X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m)
    (hhead : (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit (projectionNext k) m) : False := by
  let h := (17 / 4 : ℝ) / p
  let H := (13 / 4 : ℝ) / (p - 1)
  let ell := sharpReciprocal p
  let Lam := separationLambdaNormalized h
  let n := lpNorm p (X.inputs k)
  let b := X.pairUnit (projectionNext k) m
  let t := X.pairUnit (projectionPrev k) m / b
  let W := stationarityTotal X.inputs m / b
  let Y := X.inputUnit k m / b
  let C := min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)
  let F := separationSameFloor n
  let Pi := lpNorm p (stationarityPair X.inputs (projectionNext k))
  let Pj := lpNorm p (stationarityPair X.inputs (projectionPrev k))
  let BSum := (7 / 5 : ℝ) + (447 / 500 : ℝ) * n +
    (1 - h) * ((3 / 20 : ℝ) + (53 / 500 : ℝ) * n)
  let L := t * BSum + (1 - t) * F
  have hh := upperRay_h_parameters hp
  have hpLam := separation_same_parameters hh.1.le hh.2.1
  have hH := upper_ray_H_parameters hp
  have hpos := (sharp_upper_ray_reciprocal hp).1
  have hLam : ell ≤ Lam := by
    simpa only [ell, Lam, h, upperRayLambda, separationLambdaNormalized] using
      (actual_upper_ray_lambda_growth hp).1
  have hn0 : (21 / 100 : ℝ) ≤ n := (actual_upper_ray_input_gt_021 hp X k).le
  have hn1 : n ≤ 1 := X.input_le_one k
  have hn : 0 ≤ n := (X.input_pos k).le
  have hframe := separation_same_ordered_frame hp X k m hplus hother horder hhead
  rcases hframe with ⟨hb, ht0, ht1, hW, hY, hWC, hbudget, hobj⟩
  change (69 / 100 : ℝ) ≤ t at ht0
  change t ≤ 1 at ht1
  change 0 ≤ W at hW
  change 0 ≤ Y at hY
  change W ≤ C at hWC
  change ell * W ^ (p - 1) + (2 - ell) * Y ^ (p - 1) = 1 + t ^ (p - 1) at hbudget
  change Pi + t * Pj = W + n * Y at hobj
  have ht : 0 ≤ t := by linarith only [ht0]
  have hnScale := mul_le_mul_of_nonneg_left hn1 hpos.le
  change ell * n ≤ ell * 1 at hnScale
  have hmono : (127 / 100 : ℝ) * ell * n ≤ 2 - ell := by
    nlinarith only [hnScale, hLam, hpLam.2.1]
  have hupper := separation_same_upper (s := p - 1) (ell := ell) (n := n)
    (W := W) (Y := Y) (C := C) (t := t)
    (by linarith only [hp]) hpos.le (by linarith only [hLam, hpLam.2.1]) hn hW hY ht ht1 hWC hmono hbudget
  change W + n * Y ≤ separationSameUpperValue ell H n C t at hupper
  have hC : C ≤ 1 + (37 / 125 : ℝ) := by
    have hc : C ≤ 1 + (37 / 125 : ℝ) * h := min_le_right _ _
    linarith only [hc, hh.2.1]
  have htr := separation_same_upper_lambda_transport (ell := ell) (Lam := Lam) (H := H)
    (n := n) (C := C) (t := t) hLam hpLam.2.1 hH.1.le hH.2 hn hn1 hC ht
  have hsum : BSum + (111 / 100 : ℝ) * (Lam - ell) ≤ Pi + Pj := by
    simpa only [BSum, n, Pi, Pj, Lam, h, ell, upperRayLambda, separationLambdaNormalized] using
      actual_upper_ray_other_pair_lower9 hp X k
  have hki : k ≠ projectionNext k := by fin_cases k <;> decide
  have hfloor : F ≤ Pi := separation_actual_pair_floor hp X (projectionNext k) k hki
  have hl := separation_weighted_pair_lower hsum hfloor ht ht1
  rw [hobj] at hl
  have hlow : L + t * (111 / 100 : ℝ) * (Lam - ell) ≤ W + n * Y := by
    dsimp only [L]
    nlinarith only [hl]
  have hgap := separation_same_gap_positive hh.1.le hh.2.1 hn0 hn1 ht0 ht1
  change 0 < separationSameGap h n F t C at hgap
  have hHid : (13 / 4 : ℝ) * h / ((17 / 4 : ℝ) - h) = H := separation_actual_H_normalization hp
  have hid : separationSameGap h n F t C = L - separationSameUpperValue Lam H n C t := by
    dsimp only [separationSameGap, separationSameUpperValue, L, BSum, Lam]
    rw [hHid]
    ring
  rw [hid] at hgap
  have hd0 := sub_nonneg.mpr hLam
  have hgain := mul_nonneg (sub_nonneg.mpr ht0) hd0
  have hg : (69 / 100 : ℝ) * (111 / 100 : ℝ) * (Lam - ell) ≤
      t * (111 / 100 : ℝ) * (Lam - ell) := by nlinarith only [hgain]
  have hlower := (add_le_add (le_refl L) hg).trans hlow
  have hUpper := hupper.trans htr
  have hrel : L ≤ separationSameUpperValue Lam H n C t := by nlinarith only [hlower, hUpper]
  linarith only [hgap, hrel]

end HlawkaSchatten.AboveExponent.UpperRay
