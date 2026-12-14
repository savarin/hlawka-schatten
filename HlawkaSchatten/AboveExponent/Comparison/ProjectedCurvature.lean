/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport
public import HlawkaSchatten.AboveExponent.Calculus.ChordTaylor
public import Mathlib.Topology.Order.OrderClosed

/-!
# Pointwise projected curvature on the full nonnegative ray

The below-one bound uses the finite signed Taylor estimate. Above one,
one change of sign bounds the derivative. Continuity supplies zero.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory

noncomputable def curvatureHalfWeight (p v : ℝ) : ℝ :=
  (p - 1) * (1 - v) / 2

noncomputable def curvatureLowerAlpha (p v : ℝ) : ℝ :=
  (p - 1) * (p - 2) * ((1 - 2 * v) / 6 + (3 - p) * max (1 - 3 * v) 0 / 24)

noncomputable def curvatureUpperAlpha (p v : ℝ) : ℝ :=
  (p - 1) * (p - 2) * (2 * v - 1) / 6

private theorem chord_pos {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  nlinarith [mul_pos htpos (sub_pos.mpr hz), ht.2]

private theorem skew_eq_moment {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) (v : ℝ) :
    skewPowerRemainder p v t 1 = (p - 1) * signedChordMoment v (p - 2) 0 (1 - t) := by
  rw [skewPowerRemainder_integral hp]
  unfold signedChordMoment
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
  have hn : 0 ≤ 1 + r * (t - 1) := by
    nlinarith [mul_nonneg hr.1 ht, hr.2]
  dsimp only
  rw [abs_of_nonneg hn, show 1 + r * (t - 1) = 1 - r * (1 - t) by ring]
  simp only [pow_zero, mul_one]

private theorem first_moment_negative_parameter {v a z : ℝ}
    (ha : a ≤ 1) (hv : 0 ≤ v) (hz : z ≤ 0) :
    min 0 ((1 - 2 * v) / 6) ≤ signedChordMoment v (a - 1) 1 z := by
  let W : ℝ → ℝ := fun t => (1 - (1 + v) * t) * t
  let h : ℝ → ℝ := fun t => (1 - t * z) ^ (a - 1)
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [c]
    exact ⟨one_div_pos.mpr hvp, (div_le_one hvp).mpr (by linarith)⟩
  have hcut : (1 + v) * c = 1 := by dsimp only [c]; field_simp
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    dsimp only [W]
    apply mul_nonneg _ ht.1.le
    nlinarith [mul_pos hvp (sub_pos.mpr ht.2)]
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    dsimp only [W]
    apply mul_nonpos_of_nonpos_of_nonneg _ (hc.1.trans ht.1).le
    nlinarith [mul_pos hvp (sub_pos.mpr ht.1)]
  have hanti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [h]
    apply Real.rpow_le_rpow_of_nonpos (chord_pos (by linarith) ⟨hx.1.le, hx.2⟩)
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hz]
    · linarith
  have hWc : Continuous W := by dsimp only [W]; fun_prop
  have hbase : Continuous (fun t : ℝ => 1 - t * z) := by fun_prop
  have hh : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hbase.continuousOn.rpow_const (fun t ht => Or.inl (chord_pos (by linarith) ht).ne')
  have hW : IntervalIntegrable W volume 0 1 := hWc.intervalIntegrable _ _
  have hWh : IntervalIntegrable (fun t => W t * h t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hWc.continuousOn.mul hh)
  have hmass : (∫ t in (0 : ℝ)..1, W t) = (1 - 2 * v) / 6 := by
    calc
      _ = signedChordMoment v 0 1 0 := by simp [signedChordMoment, W]
      _ = _ := by rw [signedChordMoment_zero]; norm_num; ring
  have hb := integral_sign_change_antitone hc hleft hright hanti hW hWh
  have hnonneg : 0 ≤ h c := Real.rpow_nonneg (chord_pos (by linarith) ⟨hc.1.le, hc.2⟩).le _
  have hle : h c ≤ 1 := by
    have hbasec : (1 : ℝ) ≤ 1 - c * z := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.1.le hz]
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hbasec (by linarith : a - 1 ≤ 0)
  have hmin : min 0 ((1 - 2 * v) / 6) ≤ h c * ((1 - 2 * v) / 6) := by
    by_cases hm : 0 ≤ (1 - 2 * v) / 6
    · rw [min_eq_left hm]
      exact mul_nonneg hnonneg hm
    · have hm' : (1 - 2 * v) / 6 ≤ 0 := le_of_not_ge hm
      rw [min_eq_right hm']
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hle hm'
  rw [hmass] at hb
  convert! hmin.trans hb using 1
  simp only [signedChordMoment, pow_one, W, h]

private theorem moment_linear_above {v a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hv : 0 ≤ v) (ht : 1 ≤ t) :
    (1 - v) / 2 + a * min 0 ((1 - 2 * v) / 6) * (t - 1) ≤
      signedChordMoment v a 0 (1 - t) := by
  let m : ℝ := min 0 ((1 - 2 * v) / 6)
  let F : ℝ → ℝ := fun u => signedChordMoment v a 0 (1 - u) - a * m * (u - 1)
  have hd (u : ℝ) (hu : 1 ≤ u) :
      HasDerivAt F (a * (signedChordMoment v (a - 1) 1 (1 - u) - m)) u := by
    have hcomp := (hasDerivAt_signedChordMoment v a 0 (by linarith : 1 - u < 1)).comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    have hlinear := ((hasDerivAt_id u).sub_const 1).const_mul (a * m)
    convert! hcomp.sub hlinear using 1
    norm_num
    ring
  have hn (u : ℝ) (hu : 1 ≤ u) :
      0 ≤ a * (signedChordMoment v (a - 1) 1 (1 - u) - m) := by
    exact mul_nonneg ha0 (sub_nonneg.mpr (first_moment_negative_parameter ha1 hv (by linarith)))
  have hmono : MonotoneOn F (Ici (1 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    · intro u hu
      exact (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      exact hn u (interior_subset hu)
  have h01 := hmono (by simp) ht ht
  dsimp only [F] at h01
  rw [show (1 : ℝ) - 1 = 0 by ring, signedChordMoment_zero] at h01
  norm_num at h01
  dsimp only [m] at h01
  linarith only [h01]

private theorem continuous_skew_first {p : ℝ} (hp : 2 < p) (v : ℝ) :
    Continuous (fun t : ℝ => skewPowerRemainder p v t 1) := by
  change Continuous (fun t : ℝ => powerRemainder p t 1 - v * powerRemainder p 1 t)
  exact ((continuous_powerRemainder hp).comp (continuous_id.prodMk continuous_const)).sub
    (continuous_const.mul
      ((continuous_powerRemainder hp).comp (continuous_const.prodMk continuous_id)))

theorem skewPowerRemainder_projected_lower {p v t : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (ht : 0 ≤ t) :
    curvatureHalfWeight p v - curvatureLowerAlpha p v * max (1 - t) 0 ≤
      skewPowerRemainder p v t 1 := by
  have hpos (u : ℝ) (hu : 0 < u) :
      curvatureHalfWeight p v - curvatureLowerAlpha p v * max (1 - u) 0 ≤
        skewPowerRemainder p v u 1 := by
    rw [skew_eq_moment hp hu.le]
    by_cases hu1 : u ≤ 1
    · have hz0 : 0 ≤ 1 - u := by linarith
      have hz1 : 1 - u < 1 := by linarith
      have hm := signedChordMoment_quadratic_lower (by linarith : 0 < p - 2)
        (by linarith : p - 2 ≤ 1) hv0 hz0 hz1
      have hzsq : (1 - u) ^ 2 ≤ 1 - u := by nlinarith
      have hloss : (1 - 3 * v) * (1 - u) ^ 2 ≤ max (1 - 3 * v) 0 * (1 - u) := by
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hzsq (le_max_right _ _))
      have hc : 0 ≤ (p - 1) * (p - 2) * (3 - p) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hcLoss := mul_le_mul_of_nonneg_left hloss hc
      have hm' := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1)
      rw [max_eq_left hz0]
      dsimp only [curvatureHalfWeight, curvatureLowerAlpha]
      nlinarith only [hcLoss, hm']
    · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
      have hm := moment_linear_above (by linarith : 0 ≤ p - 2)
        (by linarith : p - 2 ≤ 1) (by linarith : 0 ≤ v) hu1'
      rw [min_eq_left (by linarith : 0 ≤ (1 - 2 * v) / 6)] at hm
      rw [max_eq_right (by linarith : 1 - u ≤ 0)]
      dsimp only [curvatureHalfWeight]
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1)]
  have hcont : Continuous (fun u : ℝ => curvatureHalfWeight p v -
      curvatureLowerAlpha p v * max (1 - u) 0) := by fun_prop
  exact le_on_closure hpos hcont.continuousOn (continuous_skew_first hp v).continuousOn
    (by rw [closure_Ioi]; convert! ht using 1 : t ∈ closure (Ioi (0 : ℝ)))

theorem skewPowerRemainder_projected_upper {p v t : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (ht : 0 ≤ t) :
    curvatureHalfWeight p v - curvatureUpperAlpha p v * max (t - 1) 0 ≤
      skewPowerRemainder p v t 1 := by
  have hpos (u : ℝ) (hu : 0 < u) :
      curvatureHalfWeight p v - curvatureUpperAlpha p v * max (u - 1) 0 ≤
        skewPowerRemainder p v u 1 := by
    rw [skew_eq_moment hp hu.le]
    by_cases hu1 : u ≤ 1
    · have hm := signedChordMoment_quadratic_lower (by linarith : 0 < p - 2)
        (by linarith : p - 2 ≤ 1) (by linarith : (1 / 4 : ℝ) ≤ v)
        (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u < 1)
      have hlin : 0 ≤ -(p - 2) * (1 - 2 * v) * (1 - u) :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
      have hquad : 0 ≤ -(p - 2) * (1 - (p - 2)) * (1 - 3 * v) * (1 - u) ^ 2 := by
        apply mul_nonneg _ (sq_nonneg _)
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
      rw [max_eq_right (by linarith : u - 1 ≤ 0)]
      dsimp only [curvatureHalfWeight]
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1),
        mul_nonneg (by linarith : 0 ≤ p - 1) hlin,
        mul_nonneg (by linarith : 0 ≤ p - 1) hquad]
    · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
      have hm := moment_linear_above (by linarith : 0 ≤ p - 2)
        (by linarith : p - 2 ≤ 1) (by linarith : 0 ≤ v) hu1'
      rw [min_eq_right (by linarith : (1 - 2 * v) / 6 ≤ 0)] at hm
      rw [max_eq_left (by linarith : 0 ≤ u - 1)]
      dsimp only [curvatureHalfWeight, curvatureUpperAlpha]
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1)]
  have hcont : Continuous (fun u : ℝ => curvatureHalfWeight p v -
      curvatureUpperAlpha p v * max (u - 1) 0) := by fun_prop
  exact le_on_closure hpos hcont.continuousOn (continuous_skew_first hp v).continuousOn
    (by rw [closure_Ioi]; convert! ht using 1 : t ∈ closure (Ioi (0 : ℝ)))

end HlawkaSchatten.AboveExponent
