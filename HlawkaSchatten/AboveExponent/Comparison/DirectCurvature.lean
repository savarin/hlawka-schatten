/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.CurvatureIdentities
public import HlawkaSchatten.AboveExponent.Calculus.SignIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp

/-!
# Direct positive-chord minimum

The first coordinate has no interior valley. The two boundary values
increase with the second coordinate under the full mean-product guard.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology

private theorem direct_base_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t + t * x / y := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hm : 0 < t * x / y := div_pos (mul_pos htp hx) hy
  linarith [ht.2]

private theorem direct_continuous (p v : ℝ) (hp : 2 < p) :
    Continuous (fun xy : ℝ × ℝ => skewPowerRemainder p v xy.1 xy.2) := by
  exact (continuous_powerRemainder hp).sub
    (continuous_const.mul ((continuous_powerRemainder hp).comp continuous_swap))

private theorem direct_deriv_first {p x y : ℝ} (hp : 2 < p) (hx : 0 < x)
    (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun u => skewPowerRemainder p v u y)
      (((p - 1) * y ^ (p - 2) * (p - 2) / y) *
        signedChordMoment v (p - 3) 1 (1 - x / y)) x := by
  have hz : 1 - x / y < 1 := by linarith [div_pos hx hy]
  have hd := (hasDerivAt_signedChordMoment v (p - 2) 0 hz).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const y))
  have hD := hd.const_mul ((p - 1) * y ^ (p - 2))
  have hEq : (fun u => skewPowerRemainder p v u y) =ᶠ[𝓝 x]
      (fun u => (p - 1) * y ^ (p - 2) * signedChordMoment v (p - 2) 0 (1 - u / y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    exact skewPowerRemainder_positive_chord hp hu.le hy v
  convert! hD.congr_of_eventuallyEq hEq using 1 <;>
    simp only [show p - 2 - 1 = p - 3 by ring, Nat.zero_add, Nat.cast_one] <;> ring

private theorem direct_moment_order {r x₁ x₂ y v : ℝ}
    (hr : 0 ≤ r) (hx₁ : 0 < x₁) (hx₂ : x₁ < x₂) (hy : 0 < y) (hv : 0 ≤ v) :
    signedChordMoment v r 1 (1 - x₂ / y) ≤
      ((1 - 1 / (1 + v) + (1 / (1 + v)) * x₂ / y) /
       (1 - 1 / (1 + v) + (1 / (1 + v)) * x₁ / y)) ^ r *
        signedChordMoment v r 1 (1 - x₁ / y) := by
  let B (x t : ℝ) := 1 - t + t * x / y
  let W (t : ℝ) := (1 - (1 + v) * t) * t * (B x₁ t) ^ r
  let h (t : ℝ) := (B x₂ t / B x₁ t) ^ r
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · exact one_div_pos.mpr hvp
    · exact (div_le_one hvp).mpr (by linarith)
  have hb₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B x₁ t := direct_base_pos hx₁ hy ht
  have hb₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B x₂ t :=
    direct_base_pos (lt_trans hx₁ hx₂) hy ht
  have hW : ContinuousOn W (Icc (0 : ℝ) 1) := by
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_id).continuousOn.mul
      (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn.rpow_const
        (fun t ht => Or.inl (hb₁ t ht).ne'))
  have hh : ContinuousOn h (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.rpow_const
    · exact (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn.div
        (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn)
        (fun t ht => (hb₁ t ht).ne'))
    · intro t ht
      exact Or.inl (div_pos (hb₂ t ht) (hb₁ t ht)).ne'
  have hmono : MonotoneOn h (Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply Real.rpow_le_rpow (div_pos (hb₂ s (Ioc_subset_Icc_self hs))
      (hb₁ s (Ioc_subset_Icc_self hs))).le _ hr
    apply (div_le_div_iff₀ (hb₁ s (Ioc_subset_Icc_self hs)) (hb₁ t (Ioc_subset_Icc_self ht))).mpr
    have hdiff : 0 ≤ (t - s) * (x₂ / y - x₁ / y) :=
      mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr ((div_le_div_iff_of_pos_right hy).mpr hx₂.le))
    dsimp only [B]
    simp only [div_eq_mul_inv] at hdiff ⊢
    nlinarith only [hdiff]
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    have hs : 0 ≤ 1 - (1 + v) * t := by
      have := (lt_div_iff₀ hvp).mp ht.2
      nlinarith
    exact mul_nonneg (mul_nonneg hs ht.1.le) (Real.rpow_nonneg (hb₁ t ⟨ht.1.le, le_trans ht.2.le hc.2⟩).le _)
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    have hs : 1 - (1 + v) * t ≤ 0 := by
      have := (div_lt_iff₀ hvp).mp ht.1
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs (le_trans hc.1.le ht.1.le))
      (Real.rpow_nonneg (hb₁ t ⟨le_trans hc.1.le ht.1.le, ht.2.le⟩).le _)
  have hi := integral_sign_change_monotone hc hleft hright hmono
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hW)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hW.mul hh))
  have heq (x : ℝ) : signedChordMoment v r 1 (1 - x / y) =
      ∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * t * (B x t) ^ r := by
    unfold signedChordMoment
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp only [B]
    rw [pow_one, show 1 - t * (1 - x / y) = 1 - t + t * x / y by ring]
  have hprod : (∫ t in (0 : ℝ)..1, W t * h t) = signedChordMoment v r 1 (1 - x₂ / y) := by
    rw [heq]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only [W, h]
    rw [Real.div_rpow (hb₂ t ht).le (hb₁ t ht).le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (hb₁ t ht) r)]
  rw [hprod, ← heq x₁] at hi
  exact hi

private theorem direct_first_endpoint_min {p x y v : ℝ}
    (hp : 3 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) (hy : 0 < y) (hv : 0 ≤ v) :
    min (skewPowerRemainder p v 0 y) (skewPowerRemainder p v 1 y) ≤
      skewPowerRemainder p v x y := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : x = 1
  · simp [hx1]
  have hxP : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hxL : x < 1 := lt_of_le_of_ne hx.2 hx1
  let f (u : ℝ) := skewPowerRemainder p v u y
  let C (u : ℝ) := (p - 1) * y ^ (p - 2) * (p - 2) / y
  let d (u : ℝ) := C u * signedChordMoment v (p - 3) 1 (1 - u / y)
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hposC (u : ℝ) : 0 < C u := by dsimp only [C]; positivity
  have hcont : Continuous f := (direct_continuous p v (by linarith)).comp (continuous_id.prodMk continuous_const)
  by_contra hf
  have hleft : f x < f 0 := lt_of_lt_of_le (lt_of_not_ge hf) (min_le_left _ _)
  have hright : f x < f 1 := lt_of_lt_of_le (lt_of_not_ge hf) (min_le_right _ _)
  obtain ⟨u, hu, hud⟩ := exists_hasDerivAt_eq_slope f d hxP
    (hcont.continuousOn) (fun t ht => direct_deriv_first (by linarith) ht.1 hy v)
  obtain ⟨z, hz, hzd⟩ := exists_hasDerivAt_eq_slope f d hxL
    (hcont.continuousOn) (fun t ht => direct_deriv_first (by linarith) (lt_trans hxP ht.1) hy v)
  have hdu : d u < 0 := by rw [hud]; exact div_neg_of_neg_of_pos (sub_neg.mpr hleft) (by simpa using hxP)
  have hdz : 0 < d z := by rw [hzd]; exact div_pos (sub_pos.mpr hright) (sub_pos.mpr hxL)
  have hmu : signedChordMoment v (p - 3) 1 (1 - u / y) < 0 := by
    by_contra hn
    have hm := mul_nonneg (hposC u).le (le_of_not_gt hn)
    exact (not_le_of_gt hdu) hm
  have hmz : 0 < signedChordMoment v (p - 3) 1 (1 - z / y) :=
    (mul_pos_iff_of_pos_left (hposC z)).mp hdz
  have hcomp := direct_moment_order (by linarith : 0 ≤ p - 3) hu.1
    (lt_trans hu.2 hz.1) hy hv
  have hc := direct_base_pos hu.1 hy
    (show 1 / (1 + v) ∈ Icc (0 : ℝ) 1 from
      ⟨(one_div_pos.mpr (by linarith : 0 < 1 + v)).le,
       (div_le_one (by linarith : 0 < 1 + v)).mpr (by linarith)⟩)
  have hc' := direct_base_pos (lt_trans hxP hz.1) hy
    (show 1 / (1 + v) ∈ Icc (0 : ℝ) 1 from
      ⟨(one_div_pos.mpr (by linarith : 0 < 1 + v)).le,
       (div_le_one (by linarith : 0 < 1 + v)).mpr (by linarith)⟩)
  have hnegative := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (div_pos hc' hc) (p - 3)) hmu
  linarith

private theorem direct_beta_value {r : ℝ} (hr : 0 ≤ r) (v : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * (1 - t) * t ^ r) =
      (2 - v * (r + 1)) / ((r + 1) * (r + 2) * (r + 3)) := by
  have hI (a : ℝ) (ha : 0 ≤ a) : IntervalIntegrable (fun t : ℝ => t ^ a) MeasureTheory.volume 0 1 :=
    (continuous_id.rpow_const (fun _ => Or.inr ha)).intervalIntegrable _ _
  have hV (a : ℝ) (ha : 0 ≤ a) : (∫ t in (0 : ℝ)..1, t ^ a) = 1 / (a + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < a)), Real.one_rpow,
      Real.zero_rpow (ne_of_gt (by linarith : 0 < a + 1)), sub_zero]
  have heq : (∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * (1 - t) * t ^ r) =
      ∫ t in (0 : ℝ)..1, t ^ r - (2 + v) * t ^ (r + 1) + (1 + v) * t ^ (r + 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    rw [Real.rpow_add ht.1, Real.rpow_add ht.1, Real.rpow_one, Real.rpow_two]
    ring
  rw [heq, intervalIntegral.integral_add
    ((hI r hr).sub ((hI (r + 1) (by linarith)).const_mul (2 + v)))
    ((hI (r + 2) (by linarith)).const_mul (1 + v)),
    intervalIntegral.integral_sub (hI r hr) ((hI (r + 1) (by linarith)).const_mul (2 + v)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hV r hr, hV (r + 1) (by linarith), hV (r + 2) (by linarith)]
  field_simp [ne_of_gt (by linarith : 0 < r + 1), ne_of_gt (by linarith : 0 < r + 2),
    ne_of_gt (by linarith : 0 < r + 3)]
  <;> ring

private theorem direct_second_moment_pos {r y v : ℝ} (hr : 0 ≤ r) (hy : 0 < y)
    (hv : 0 ≤ v) (hmean : v * (r + 1) < 2) :
    0 < ∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * (1 - t) * (1 - t + t / y) ^ r := by
  let B (t : ℝ) := 1 - t + t / y
  let W (t : ℝ) := (1 - (1 + v) * t) * (1 - t) * t ^ r
  let h (t : ℝ) := (1 / t - 1 + 1 / y) ^ r
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hvp, (div_le_one hvp).mpr (by linarith)⟩
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B t := by
    convert direct_base_pos (by norm_num : (0 : ℝ) < 1) hy ht using 1 <;> simp [B]
  have hbase (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < 1 / t - 1 + 1 / y := by
    have hrec : 1 ≤ 1 / t := (one_le_div ht.1).mpr ht.2
    linarith [one_div_pos.mpr hy]
  have hanti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply Real.rpow_le_rpow (hbase t ht).le _ hr
    linarith [one_div_le_one_div_of_le hs.1 hst]
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    have hs : 0 ≤ 1 - (1 + v) * t := by
      have hh := (lt_div_iff₀ hvp).mp ht.2
      nlinarith only [hh]
    exact mul_nonneg (mul_nonneg hs (sub_nonneg.mpr (le_trans ht.2.le hc.2))) (Real.rpow_nonneg ht.1.le _)
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    have hs : 1 - (1 + v) * t ≤ 0 := by
      have hh := (div_lt_iff₀ hvp).mp ht.1
      nlinarith only [hh]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr ht.2.le))
      (Real.rpow_nonneg (le_trans hc.1.le ht.1.le) _)
  have hWI : IntervalIntegrable W MeasureTheory.volume 0 1 := by
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)).mul
      (continuous_id.rpow_const (fun _ => Or.inr hr))).intervalIntegrable _ _
  have hVI : IntervalIntegrable
      (fun t : ℝ => (1 - (1 + v) * t) * (1 - t) * (B t) ^ r) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)).continuousOn.mul
      (((continuous_const.sub continuous_id).add (continuous_id.div_const y)).continuousOn.rpow_const
        (fun t ht => Or.inl (hB t ht).ne'))
  have hEq : EqOn (fun t => W t * h t)
      (fun t => (1 - (1 + v) * t) * (1 - t) * (B t) ^ r) (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only [W, h]
    rw [mul_assoc ((1 - (1 + v) * t) * (1 - t)) (t ^ r),
      ← Real.mul_rpow ht.1.le (hbase t ⟨ht.1, ht.2.le⟩).le]
    have hb : t * (1 / t - 1 + 1 / y) = B t := by
      dsimp only [B]
      field_simp [ht.1.ne', hy.ne']
      <;> ring
    rw [hb]
  have hWhI : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1 :=
    hVI.congr_uIoo (by simpa [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hEq.symm)
  have hi := integral_sign_change_antitone hc hleft hright hanti hWI hWhI
  have hmass : 0 < ∫ t in (0 : ℝ)..1, W t := by
    rw [direct_beta_value hr]
    exact div_pos (sub_pos.mpr hmean) (by positivity)
  have hhc : 0 < h c := Real.rpow_pos_of_pos (hbase c hc) r
  have heqint := intervalIntegral.integral_congr_Ioo_of_le
    (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1) hEq
  rw [heqint] at hi
  simpa only [B] using lt_of_lt_of_le (mul_pos hhc hmass) hi

private theorem direct_deriv_second {p y v : ℝ} (hp : 3 ≤ p) (hy : 0 < y) :
    HasDerivAt (fun u => skewPowerRemainder p v 1 u)
      (((p - 1) * (p - 2) * y ^ (p - 3)) *
        (∫ t in (0 : ℝ)..1,
          (1 - (1 + v) * t) * (1 - t) * (1 - t + t / y) ^ (p - 3))) y := by
  let z : ℝ := 1 - 1 / y
  have hz : z < 1 := by dsimp only [z]; linarith [one_div_pos.mpr hy]
  have hdz : HasDerivAt (fun u : ℝ => 1 - 1 / u) (1 / y ^ 2) y := by
    convert! (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id y) hy.ne') using 1 <;>
      simp only [id_eq] <;> ring
  have hdM := (hasDerivAt_signedChordMoment v (p - 2) 0 hz).comp y hdz
  have hdP := (hasDerivAt_id y).rpow_const (p := p - 2) (Or.inl hy.ne')
  have hD := (hdP.mul hdM).const_mul (p - 1)
  have hEq : (fun u => skewPowerRemainder p v 1 u) =ᶠ[𝓝 y]
      (fun u => (p - 1) * (u ^ (p - 2) * signedChordMoment v (p - 2) 0 (1 - 1 / u))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
    rw [skewPowerRemainder_positive_chord (by linarith) (by norm_num) hu v]
    ring
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t * z := by
    convert direct_base_pos (by norm_num : (0 : ℝ) < 1) hy ht using 1 <;> dsimp [z] <;> ring
  have hI (k : ℕ) (a : ℝ) : IntervalIntegrable
      (fun t : ℝ => (1 - (1 + v) * t) * t ^ k * (1 - t * z) ^ a) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).mul (continuous_id.pow k)).continuousOn).mul
      ((continuous_const.sub (continuous_id.mul continuous_const)).continuousOn.rpow_const
        (fun t ht => Or.inl (hB t ht).ne'))
  have hmoment : signedChordMoment v (p - 2) 0 z - (1 / y) * signedChordMoment v (p - 3) 1 z =
      ∫ t in (0 : ℝ)..1,
        (1 - (1 + v) * t) * (1 - t) * (1 - t + t / y) ^ (p - 3) := by
    unfold signedChordMoment
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hI 0 (p - 2)) ((hI 1 (p - 3)).const_mul (1 / y))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only
    rw [pow_zero, pow_one, mul_one, show p - 2 = (p - 3) + 1 by ring,
      Real.rpow_add (hB t ht), Real.rpow_one]
    rw [show 1 - t * z = 1 - t + t / y by dsimp [z]; ring]
    ring
  have hpow : y ^ (p - 2) = y ^ (p - 3) * y := by
    rw [show p - 2 = (p - 3) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  convert! hD.congr_of_eventuallyEq hEq using 1
  rw [← hmoment]
  dsimp only [z]
  simp only [id_eq, Function.comp_apply, Nat.zero_add, one_mul]
  rw [show p - 2 - 1 = p - 3 by ring, hpow]
  norm_num
  field_simp [hy.ne']
  <;> ring

private theorem direct_second_monotone {p v : ℝ} (hp : 3 ≤ p) (hv : 0 ≤ v)
    (hmean : v * (p - 2) < 2) :
    MonotoneOn (fun y => skewPowerRemainder p v 1 y) (Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · exact ((direct_continuous p v (by linarith)).comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro y hy
    exact (direct_deriv_second hp (by simpa using hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hyP : 0 < y := by simpa using hy
    rw [(direct_deriv_second hp hyP).deriv]
    have hp1 : 0 < p - 1 := by linarith
    have hp2 : 0 < p - 2 := by linarith
    exact mul_nonneg (by positivity)
      (direct_second_moment_pos (by linarith : 0 ≤ p - 3) hyP hv
        (by convert hmean using 1 <;> ring)).le

theorem skewPowerRemainder_direct {p v x y Y : ℝ}
    (hp : 3 ≤ p) (hv0 : 0 ≤ v) (hv1 : v < 1) (hmean : v * (p - 2) < 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hY : 0 < Y) (hYy : Y ≤ y) (hy1 : y ≤ 1) :
    min ((p - 1 - v) * Y ^ (p - 2) / p) (skewPowerRemainder p v 1 Y) ≤
      skewPowerRemainder p v x y := by
  have hy : 0 < y := lt_of_lt_of_le hY hYy
  have hz : skewPowerRemainder p v 0 Y ≤ skewPowerRemainder p v 0 y := by
    rw [skewPowerRemainder_zero_left (by linarith) hY.le,
      skewPowerRemainder_zero_left (by linarith) hy.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY.le hYy (by linarith)) (by linarith))
      (by linarith)
  have ho := direct_second_monotone hp hv0 hmean hY hy hYy
  calc
    _ = min (skewPowerRemainder p v 0 Y) (skewPowerRemainder p v 1 Y) := by
      rw [skewPowerRemainder_zero_left (by linarith) hY.le]
    _ ≤ min (skewPowerRemainder p v 0 y) (skewPowerRemainder p v 1 y) := min_le_min hz ho
    _ ≤ _ := direct_first_endpoint_min hp ⟨hx0, hx1⟩ hy hv0

end HlawkaSchatten.AboveExponent
