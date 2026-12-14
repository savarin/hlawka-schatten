/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Positive scalar chord moments

The fixed integration interval is compact. The parameter domain is
strictly below one, so all real power bases stay strictly positive.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus
open MeasureTheory Set

noncomputable def signedChordMoment (v a : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * t ^ k * (1 - t * z) ^ a

private theorem moment_chord_pos {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hmul := mul_pos htpos (sub_pos.mpr hz)
  nlinarith [ht.2]

private theorem moment_monomial_integral (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k) = 1 / ((k : ℝ) + 1) := by
  have hden : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    convert! (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hden]
  have hc : Continuous (fun t : ℝ => t ^ k) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _hx => hder x) (hc.intervalIntegrable (0 : ℝ) 1)
  simpa only [one_pow, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero] using hint

theorem hasDerivAt_signedChordMoment (v a : ℝ) (k : ℕ) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun u => signedChordMoment v a k u)
      (-a * signedChordMoment v (a - 1) (k + 1) z) z := by
  let F : ℝ → ℝ → ℝ := fun u t => (1 - (1 + v) * t) * t ^ k * (1 - t * u) ^ a
  let slope : ℝ → ℝ := fun t =>
    -a * ((1 - (1 + v) * t) * t ^ (k + 1) * (1 - t * z) ^ (a - 1))
  have hbase : ContDiff ℝ 1 (fun w : ℝ × ℝ => 1 - w.2 * w.1) := by fun_prop
  have hweight : ContDiff ℝ 1 (fun w : ℝ × ℝ => (1 - (1 + v) * w.2) * w.2 ^ k) := by
    fun_prop
  have hCF : ContDiffOn ℝ 1 F.uncurry (Iio (1 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1
      (fun w : ℝ × ℝ => ((1 - (1 + v) * w.2) * w.2 ^ k) * (1 - w.2 * w.1) ^ a) _
    exact hweight.contDiffOn.mul (hbase.contDiffOn.rpow_const_of_ne
      (fun w hw => (moment_chord_pos hw.1 hw.2).ne'))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun u => F u t) (slope t) z := by
    have hb : HasDerivAt (fun u : ℝ => 1 - t * u) (-t) z := by
      convert! (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).const_mul t) using 1
      simp only [zero_sub, mul_one]
    have hr := hb.rpow_const (p := a) (Or.inl (moment_chord_pos hz ht).ne')
    convert hr.const_mul ((1 - (1 + v) * t) * t ^ k) using 1
    dsimp only [slope]
    rw [pow_succ]
    ring
  have hparam := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := F) (s := Ioc (0 : ℝ) 1) (isOpen_Iio.mem_nhds hz)
    (k := Icc (0 : ℝ) 1) isCompact_Icc
    (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤) Ioc_subset_Icc_self hCF
  have hDcont : ContinuousOn (fun t : ℝ => fderiv ℝ (fun u => F u t) z) (Icc (0 : ℝ) 1) := by
    exact (hCF.fderiv_left isOpen_Iio (n := 0)).continuousOn.comp
      ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht => ⟨hz, ht⟩)
  have hDint : IntegrableOn (fun t : ℝ => fderiv ℝ (fun u => F u t) z) (Ioc (0 : ℝ) 1) :=
    hDcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd := hparam.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hDint (1 : ℝ)] at hd
  have hvalue : (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun u => F u t) z 1) =
      -a * signedChordMoment v (a - 1) (k + 1) z := by
    calc
      _ = ∫ t in Ioc (0 : ℝ) 1, slope t := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [(hder t (Ioc_subset_Icc_self ht)).hasFDerivAt.fderiv]
        simp
      _ = _ := by
        unfold signedChordMoment
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        dsimp only [slope]
        rw [integral_const_mul]
  rw [hvalue] at hd
  have hfun : (fun u => signedChordMoment v a k u) =
      (fun u => ∫ t in Ioc (0 : ℝ) 1, F u t) := by
    funext u
    exact intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  rw [hfun]
  exact hd

theorem signedChordMoment_zero (v a : ℝ) (k : ℕ) :
    signedChordMoment v a k 0 =
      1 / ((k : ℝ) + 1) - (1 + v) / ((k : ℝ) + 2) := by
  unfold signedChordMoment
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one]
  have hfun : (fun t : ℝ => (1 - (1 + v) * t) * t ^ k) =
      (fun t => t ^ k - (1 + v) * t ^ (k + 1)) := by
    funext t
    rw [pow_succ]
    ring
  have hP : Continuous (fun t : ℝ => t ^ k) := by fun_prop
  have hQ : Continuous (fun t : ℝ => (1 + v) * t ^ (k + 1)) := by fun_prop
  rw [hfun, intervalIntegral.integral_sub
    (hP.intervalIntegrable _ _) (hQ.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, moment_monomial_integral, moment_monomial_integral]
  norm_num [Nat.cast_add, Nat.cast_one, add_assoc, div_eq_mul_inv]

end HlawkaSchatten.AboveExponent.Calculus
