/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.ChordMoments
public import HlawkaSchatten.AboveExponent.Calculus.SignIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A finite Taylor lower bound for a signed chord moment

The third derivative has the required sign by one change of sign in
the integration weight. All integrability and derivative obligations
are discharged here, before the scalar curvature estimates use them.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus
open Set MeasureTheory

private theorem chord_positive {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  nlinarith [mul_pos htpos (sub_pos.mpr hz), ht.2]

theorem signedChordMoment_third_nonpos {v a z : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hv : (1 / 4 : ℝ) ≤ v)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    signedChordMoment v (a - 3) 3 z ≤ 0 := by
  let W : ℝ → ℝ := fun t => (1 - (1 + v) * t) * t ^ 3
  let h : ℝ → ℝ := fun t => (1 - t * z) ^ (a - 3)
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [c]
    constructor
    · positivity
    · exact (div_le_one hvp).mpr (by linarith)
  have hcut : (1 + v) * c = 1 := by dsimp only [c]; field_simp
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    dsimp only [W]
    apply mul_nonneg _ (pow_nonneg ht.1.le 3)
    nlinarith [mul_pos hvp (sub_pos.mpr ht.2)]
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    dsimp only [W]
    apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (hc.1.trans ht.1).le 3)
    nlinarith [mul_pos hvp (sub_pos.mpr ht.1)]
  have hmono : MonotoneOn h (Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [h]
    apply Real.rpow_le_rpow_of_nonpos (chord_positive hz1 ⟨hy.1.le, hy.2⟩)
    · nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hxy)]
    · linarith
  have hWc : Continuous W := by dsimp only [W]; fun_prop
  have hbase : Continuous (fun t : ℝ => 1 - t * z) := by fun_prop
  have hhc : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hbase.continuousOn.rpow_const (fun t ht => Or.inl (chord_positive hz1 ht).ne')
  have hW : IntervalIntegrable W volume 0 1 := hWc.intervalIntegrable _ _
  have hWh : IntervalIntegrable (fun t => W t * h t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hWc.continuousOn.mul hhc)
  have hmass : (∫ t in (0 : ℝ)..1, W t) = (1 - 4 * v) / 20 := by
    calc
      _ = signedChordMoment v 0 3 0 := by simp [signedChordMoment, W]
      _ = _ := by rw [signedChordMoment_zero]; norm_num; ring
  have hbound := integral_sign_change_monotone hc hleft hright hmono hW hWh
  change (∫ t in (0 : ℝ)..1, W t * h t) ≤ 0
  apply hbound.trans
  rw [hmass]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact Real.rpow_nonneg (chord_positive hz1 ⟨hc.1.le, hc.2⟩).le (a - 3)
  · linarith

private theorem monotone_chord_domain {f d : ℝ → ℝ}
    (hf : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ d x) : MonotoneOn f (Ico (0 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0 : ℝ) 1)
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact hd x (interior_subset hx)

theorem signedChordMoment_quadratic_lower {v a z : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hv : (1 / 4 : ℝ) ≤ v)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 - v) / 2 - a * (1 - 2 * v) * z / 6 -
      a * (1 - a) * (1 - 3 * v) * z ^ 2 / 24 ≤ signedChordMoment v a 0 z := by
  let b : ℝ := a * (1 - a) * (1 - 3 * v) / 24
  let c : ℝ := a * (1 - 2 * v) / 6
  let F : ℝ → ℝ := fun u => signedChordMoment v a 0 u - ((1 - v) / 2 - c * u - b * u ^ 2)
  let F1 : ℝ → ℝ := fun u => -a * signedChordMoment v (a - 1) 1 u + c + 2 * b * u
  let F2 : ℝ → ℝ := fun u => a * (a - 1) * signedChordMoment v (a - 2) 2 u + 2 * b
  have hc : 0 ≤ a * (a - 1) * (a - 2) := by
    simpa only [mul_assoc] using
      mul_nonneg ha0.le (mul_nonneg_of_nonpos_of_nonpos (by linarith : a - 1 ≤ 0)
        (by linarith : a - 2 ≤ 0))
  have h2 (u : ℝ) (hu : u < 1) :
      HasDerivAt F2 (-a * (a - 1) * (a - 2) * signedChordMoment v (a - 3) 3 u) u := by
    have h := ((hasDerivAt_signedChordMoment v (a - 2) 2 hu).const_mul
      (a * (a - 1))).add_const (2 * b)
    convert! h using 1
    rw [show a - 2 - 1 = a - 3 by ring]
    ring
  have hm2 : MonotoneOn F2 (Ico (0 : ℝ) 1) := by
    apply monotone_chord_domain (fun u hu => h2 u hu.2)
    intro u hu
    have hm := signedChordMoment_third_nonpos ha0 ha1 hv hu.1 hu.2
    have hn := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) hm
    convert! hn using 1 <;> ring
  have h20 : F2 0 = 0 := by
    dsimp only [F2]
    rw [signedChordMoment_zero]
    norm_num
    dsimp only [b]
    ring
  have hn2 (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ F2 u := by
    rw [← h20]
    exact hm2 (by norm_num) hu hu.1
  have h1 (u : ℝ) (hu : u < 1) : HasDerivAt F1 (F2 u) u := by
    have h := (((hasDerivAt_signedChordMoment v (a - 1) 1 hu).const_mul (-a)).add_const c).add
      ((hasDerivAt_id u).const_mul (2 * b))
    convert! h using 1 <;> dsimp only [F1, F2]
    rw [show a - 1 - 1 = a - 2 by ring]
    ring
  have hm1 : MonotoneOn F1 (Ico (0 : ℝ) 1) :=
    monotone_chord_domain (fun u hu => h1 u hu.2) hn2
  have h10 : F1 0 = 0 := by
    dsimp only [F1]
    rw [signedChordMoment_zero]
    norm_num
    dsimp only [c]
    ring
  have hn1 (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ F1 u := by
    rw [← h10]
    exact hm1 (by norm_num) hu hu.1
  have h0 (u : ℝ) (hu : u < 1) : HasDerivAt F (F1 u) u := by
    have hpoly := ((hasDerivAt_const u ((1 - v) / 2)).sub
      ((hasDerivAt_id u).const_mul c)).sub ((hasDerivAt_pow 2 u).const_mul b)
    have h := (hasDerivAt_signedChordMoment v a 0 hu).sub hpoly
    convert! h using 1 <;> dsimp only [F, F1]
    norm_num
    ring
  have hm : MonotoneOn F (Ico (0 : ℝ) 1) :=
    monotone_chord_domain (fun u hu => h0 u hu.2) hn1
  have h00 : F 0 = 0 := by
    dsimp only [F]
    rw [signedChordMoment_zero]
    norm_num
    ring
  have hn : 0 ≤ F z := by
    rw [← h00]
    exact hm (by norm_num) ⟨hz0, hz1⟩ hz0
  dsimp only [F, b, c] at hn
  nlinarith only [hn]

end HlawkaSchatten.AboveExponent.Calculus
