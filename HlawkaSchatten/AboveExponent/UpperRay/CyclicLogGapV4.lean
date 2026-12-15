module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicEntropyBoundV2
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuAnchorsV2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual logarithmic parameters, including the zero pair at t = 1. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Filter
open scoped Topology

noncomputable def cyclicLogGap (p t : ℝ) : ℝ :=
  Real.log (2 + t ^ p) - Real.log (1 + 2 * ((1 - t) / 2) ^ p)

theorem nonnegative_base_power_hasDerivAt {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    HasDerivAt (fun z : ℝ => a ^ z) (a ^ p * Real.log a) p := by
  rcases ha.eq_or_lt with hz | hpos
  · subst a
    have he : (fun z : ℝ => (0 : ℝ) ^ z) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hp] with z hz
      exact Real.zero_rpow hz.ne'
    simpa only [Real.log_zero, mul_zero] using
      (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq he
  · exact (Real.hasStrictDerivAt_const_rpow hpos p).hasDerivAt

theorem cyclicLogGap_eq_log_ratio {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cyclicLogGap p t = Real.log ((2 + t ^ p) / (1 + 2 * ((1 - t) / 2) ^ p)) := by
  have hn : 0 < 2 + t ^ p := by positivity
  have hd : 0 < 1 + 2 * ((1 - t) / 2) ^ p := by
    have h : 0 ≤ (1 - t) / 2 := by linarith
    positivity
  exact (Real.log_div hn.ne' hd.ne').symm

theorem cyclicLogGap_lower {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    (17 / 25 : ℝ) < cyclicLogGap p t := by
  have hp0 : 0 < p := by linarith
  have ht : 0 ≤ t := by linarith
  have hr0 : 0 ≤ (1 - t) / 2 := by linarith
  have hr1 : (1 - t) / 2 ≤ (1 / 4 : ℝ) := by linarith
  have hpow := (Real.rpow_le_rpow hr0 hr1 hp0.le).trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1) (by linarith : (4 : ℝ) ≤ p))
  norm_num at hpow
  have hn := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 2 + t ^ p by linarith only [Real.rpow_nonneg ht p])
  have hd := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 1 + 2 * ((1 - t) / 2) ^ p by positivity)
  unfold cyclicLogGap
  linarith only [hn, hd, hpow, log_two_gt_069]

theorem cyclicLogGap_hasDerivAt {p t : ℝ} (hp : 0 < p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun z : ℝ => cyclicLogGap z t)
      (t ^ p * Real.log t / (2 + t ^ p) -
        2 * ((1 - t) / 2) ^ p * Real.log ((1 - t) / 2) /
          (1 + 2 * ((1 - t) / 2) ^ p)) p := by
  have hr : 0 ≤ (1 - t) / 2 := by linarith
  have hT := (nonnegative_base_power_hasDerivAt ht0 hp).const_add 2
  have hR := ((nonnegative_base_power_hasDerivAt hr hp).const_mul 2).const_add 1
  have hn : 2 + t ^ p ≠ 0 := by positivity
  have hd : 1 + 2 * ((1 - t) / 2) ^ p ≠ 0 := by positivity
  convert! (hT.log hn).sub (hR.log hd) using 1 <;>
    (try simp only [cyclicLogGap, Pi.sub_apply, Function.comp_def]) <;> ring

end HlawkaSchatten.AboveExponent.UpperRay
