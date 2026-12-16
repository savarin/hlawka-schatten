/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.CurvatureIdentities
public import HlawkaSchatten.AboveExponent.Calculus.SignIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FunProp

/-! The nonnegative first coordinate has its minimum at zero when `(p-1)v <= 1`. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology

private theorem chord_base_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t + t * x / y := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hm : 0 < t * x / y := div_pos (mul_pos htp hx) hy
  linarith [ht.2]

private theorem weighted_power_integral {r : ℝ} (hr : 0 ≤ r) (v : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * t ^ (r + 1)) =
      (1 - v * (r + 2)) / ((r + 2) * (r + 3)) := by
  have hI (a : ℝ) (ha : 0 ≤ a) :
      IntervalIntegrable (fun t : ℝ => t ^ a) MeasureTheory.volume 0 1 :=
    (continuous_id.rpow_const (fun _ => Or.inr ha)).intervalIntegrable _ _
  have hV (a : ℝ) (ha : 0 ≤ a) :
      (∫ t in (0 : ℝ)..1, t ^ a) = 1 / (a + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < a)), Real.one_rpow,
      Real.zero_rpow (ne_of_gt (by linarith : 0 < a + 1)), sub_zero]
  have heq : (∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * t ^ (r + 1)) =
      ∫ t in (0 : ℝ)..1, t ^ (r + 1) - (1 + v) * t ^ (r + 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    have h1 : t ^ (r + 1) = t ^ r * t := by
      rw [Real.rpow_add ht.1, Real.rpow_one]
    have h2 : t ^ (r + 2) = t ^ r * t ^ (2 : ℕ) := by
      rw [Real.rpow_add ht.1]
      exact congrArg (fun y : ℝ => t ^ r * y) (Real.rpow_natCast t 2)
    rw [h1, h2]
    ring
  rw [heq, intervalIntegral.integral_sub (hI (r + 1) (by linarith))
    ((hI (r + 2) (by linarith)).const_mul (1 + v)),
    intervalIntegral.integral_const_mul, hV (r + 1) (by linarith), hV (r + 2) (by linarith)]
  field_simp [ne_of_gt (by linarith : 0 < r + 2), ne_of_gt (by linarith : 0 < r + 3)]
  <;> ring

private theorem first_chord_moment_nonneg {r x y v : ℝ}
    (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y) (hv : 0 ≤ v)
    (hmean : v * (r + 2) ≤ 1) :
    0 ≤ signedChordMoment v r 1 (1 - x / y) := by
  let W (t : ℝ) := (1 - (1 + v) * t) * t ^ (r + 1)
  let h (t : ℝ) := (1 / t - 1 + x / y) ^ r
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hvp, (div_le_one hvp).mpr (by linarith)⟩
  have hbase (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < 1 / t - 1 + x / y := by
    have hrec : 1 ≤ 1 / t := (one_le_div ht.1).mpr ht.2
    linarith [div_pos hx hy]
  have hanti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply Real.rpow_le_rpow (hbase t ht).le _ hr
    linarith [one_div_le_one_div_of_le hs.1 hst]
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    have hs : 0 ≤ 1 - (1 + v) * t := by
      have hh := (lt_div_iff₀ hvp).mp ht.2
      nlinarith only [hh]
    exact mul_nonneg hs (Real.rpow_nonneg ht.1.le _)
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    have hs : 1 - (1 + v) * t ≤ 0 := by
      have hh := (div_lt_iff₀ hvp).mp ht.1
      nlinarith only [hh]
    exact mul_nonpos_of_nonpos_of_nonneg hs
      (Real.rpow_nonneg (le_trans hc.1.le ht.1.le) _)
  have hWI : IntervalIntegrable W MeasureTheory.volume 0 1 :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ r + 1)))).intervalIntegrable _ _
  have hVI : IntervalIntegrable
      (fun t : ℝ => (1 - (1 + v) * t) * t * (1 - t + t * x / y) ^ r)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_id).continuousOn.mul
      (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn.rpow_const
        (fun t ht => Or.inl (chord_base_pos hx hy ht).ne'))
  have hEq : EqOn (fun t => W t * h t)
      (fun t => (1 - (1 + v) * t) * t * (1 - t + t * x / y) ^ r)
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only [W, h]
    rw [Real.rpow_add ht.1, Real.rpow_one]
    have hb : t * (1 / t - 1 + x / y) = 1 - t + t * x / y := by
      field_simp [ht.1.ne']
      <;> ring
    rw [show (1 - (1 + v) * t) * (t ^ r * t) * (1 / t - 1 + x / y) ^ r =
      (1 - (1 + v) * t) * t * (t ^ r * (1 / t - 1 + x / y) ^ r) by ring,
      ← Real.mul_rpow ht.1.le (hbase t ⟨ht.1, ht.2.le⟩).le, hb]
  have hWhI : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1 :=
    hVI.congr_uIoo (by simpa [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hEq.symm)
  have hi := integral_sign_change_antitone hc hleft hright hanti hWI hWhI
  have hmass : 0 ≤ ∫ t in (0 : ℝ)..1, W t := by
    rw [weighted_power_integral hr]
    exact div_nonneg (sub_nonneg.mpr hmean) (by positivity)
  have hn := (mul_nonneg (Real.rpow_nonneg (hbase c hc).le r) hmass).trans hi
  rw [intervalIntegral.integral_congr_Ioo_of_le
    (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1) hEq] at hn
  convert hn using 1
  unfold signedChordMoment
  apply intervalIntegral.integral_congr
  intro t _ht
  simp only [pow_one]
  congr 2
  ring

private theorem first_derivative {p x y : ℝ} (hp : 2 < p) (hx : 0 < x)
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

/-- Includes the closed first-coordinate zero endpoint and the equality case `(p-1)v = 1`. -/
theorem skewPowerRemainder_first_monotone {p y v : ℝ}
    (hp : 3 ≤ p) (hy : 0 < y) (hv : 0 ≤ v) (hmean : (p - 1) * v ≤ 1) :
    MonotoneOn (fun x => skewPowerRemainder p v x y) (Ici (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · exact (((continuous_powerRemainder (by linarith : 2 < p)).sub
      (continuous_const.mul ((continuous_powerRemainder (by linarith : 2 < p)).comp
        continuous_swap))).comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro x hx
    have hxP : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    exact (first_derivative (by linarith) hxP hy v).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxP : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    rw [(first_derivative (by linarith) hxP hy v).deriv]
    have hp1 : 0 ≤ p - 1 := by linarith only [hp]
    have hp2 : 0 ≤ p - 2 := by linarith only [hp]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hp1 (Real.rpow_nonneg hy.le _)) hp2) hy.le)
      (first_chord_moment_nonneg (by linarith : 0 ≤ p - 3) hxP hy hv
        (by convert hmean using 1 <;> ring))

/-- Direct uniform lower curvature, with no upper bound on the actual first coordinate. -/
theorem skewPowerRemainder_direct_zero {p v x y Y : ℝ}
    (hp : 3 ≤ p) (hv : 0 ≤ v) (hmean : (p - 1) * v ≤ 1)
    (hx : 0 ≤ x) (hY : 0 < Y) (hYy : Y ≤ y) :
    (p - 1 - v) * Y ^ (p - 2) / p ≤ skewPowerRemainder p v x y := by
  have hy : 0 < y := hY.trans_le hYy
  have hv1 : v ≤ 1 := by nlinarith [mul_nonneg hv (by linarith : 0 ≤ p - 2)]
  have hz := skewPowerRemainder_first_monotone hp hy hv hmean
    (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) hx hx
  change skewPowerRemainder p v 0 y ≤ skewPowerRemainder p v x y at hz
  rw [skewPowerRemainder_zero_left (by linarith) hy.le] at hz
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hY.le hYy (by linarith : 0 ≤ p - 2)) (by linarith : 0 ≤ p - 1 - v))
    (by linarith : 0 ≤ p)).trans hz

end HlawkaSchatten.AboveExponent.Uniform
