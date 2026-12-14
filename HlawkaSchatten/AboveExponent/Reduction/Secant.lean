/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.SignedPower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A continuous extension of the normalized secant

An averaged derivative gives the endpoint value one even though the raw
quotient uses total division and has value zero at that endpoint. The
exponent and the secant endpoint may vary together.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open MeasureTheory

/-- The signed extension of the two-point power mean. -/
noncomputable def secantMean (p v : ℝ) : ℝ := ((1 + |v| ^ p) / 2) ^ (1 / p)

/-- Its derivative in the second variable, including zero. -/
noncomputable def secantMeanSlope (p v : ℝ) : ℝ :=
  (1 / 2) * ((1 + |v| ^ p) / 2) ^ (1 / p - 1) * |v| ^ (p - 2) * v

/-- The secant extended by its averaged derivative rather than by total division. -/
noncomputable def secantAverage (p v : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, secantMeanSlope p (1 + t * (v - 1))

/-- Differentiability through every signed scalar, with no nonzero-coordinate premise. -/
theorem hasDerivAt_secantMean {p : ℝ} (hp : 2 < p) (v : ℝ) :
    HasDerivAt (secantMean p) (secantMeanSlope p v) v := by
  have hp0 : 0 < p := by linarith
  have hb : 0 < (1 + |v| ^ p) / 2 := by positivity
  have hi := ((hasDerivAt_abs_rpow v (by linarith : 1 < p)).const_add 1).div_const 2
  have hd := hi.rpow_const (p := 1 / p) (Or.inl hb.ne')
  convert hd using 1
  · rfl
  · unfold secantMeanSlope
    field_simp [hp0.ne']

private theorem continuous_secantMeanSlope_comp {α : Type*} [TopologicalSpace α]
    (p v : α → ℝ) (hc : Continuous p) (hv : Continuous v) (hp : ∀ a, 2 < p a) :
    Continuous (fun a => secantMeanSlope (p a) (v a)) := by
  have hi : Continuous (fun a => |v a| ^ p a) :=
    hv.abs.rpow hc (fun a => Or.inr (by linarith [hp a]))
  have hb : Continuous (fun a => (1 + |v a| ^ p a) / 2) :=
    (continuous_const.add hi).div_const 2
  have hr : Continuous (fun a => 1 / p a - 1) :=
    (continuous_const.div hc (fun a => by linarith [hp a])).sub continuous_const
  have ho := hb.rpow hr (fun _ => Or.inl (by positivity))
  have hs : Continuous (fun a => |v a| ^ (p a - 2)) :=
    hv.abs.rpow (hc.sub continuous_const) (fun a => Or.inr (by linarith [hp a]))
  exact ((continuous_const.mul ho).mul hs).mul hv

/-- Joint continuity in both the exponent and every signed secant endpoint. -/
theorem continuousOn_secantAverage :
    ContinuousOn (fun z : ℝ × ℝ => secantAverage z.1 z.2) {z | 2 < z.1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {z : ℝ × ℝ // 2 < z.1}
  have hp : Continuous (fun z : P × ℝ => z.1.val.1) :=
    (continuous_subtypeVal.comp continuous_fst).fst
  have hv : Continuous (fun z : P × ℝ => 1 + z.2 * (z.1.val.2 - 1)) :=
    continuous_const.add (continuous_snd.mul
      ((continuous_subtypeVal.comp continuous_fst).snd.sub continuous_const))
  have hF : Continuous (fun z : P × ℝ =>
      secantMeanSlope z.1.val.1 (1 + z.2 * (z.1.val.2 - 1))) :=
    continuous_secantMeanSlope_comp _ _ hp hv (fun z => z.1.property)
  have hI : Continuous (fun z : P =>
      ∫ t in (0 : ℝ)..1, secantMeanSlope z.val.1 (1 + t * (z.val.2 - 1))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 1
  exact continuous_const.mul hI

/-- The continuous endpoint value is one. -/
theorem secantAverage_one {p : ℝ} (_hp : 2 < p) : secantAverage p 1 = 1 := by
  norm_num [secantAverage, secantMeanSlope]

/-- Away from the endpoint the average is exactly the ordinary normalized quotient. -/
theorem secantAverage_eq_quotient {p v : ℝ} (hp : 2 < p) (hv : 0 ≤ v) (hv1 : v ≠ 1) :
    secantAverage p v = 2 * (1 - ((1 + v ^ p) / 2) ^ (1 / p)) / (1 - v) := by
  have hD : Continuous (secantMeanSlope p) :=
    continuous_secantMeanSlope_comp (fun _ : ℝ => p) id continuous_const continuous_id
      (fun _ => hp)
  have hpath : Continuous (fun t : ℝ => 1 + t * (v - 1)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ht := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := secantMean p) (f' := secantMeanSlope p) (z₀ := (1 : ℝ)) (z₁ := v - 1)
    (by simpa only [smul_eq_mul, Function.comp_def] using (hD.comp hpath).continuousOn)
    (fun t _ => hasDerivAt_secantMean hp (1 + t • (v - 1)))
  have htv : (v - 1) *
      (∫ t in (0 : ℝ)..1, secantMeanSlope p (1 + t * (v - 1))) =
      ((1 + v ^ p) / 2) ^ (1 / p) - 1 := by
    simpa [secantMean, smul_eq_mul, show (1 : ℝ) + (v - 1) = v by ring,
      abs_of_nonneg hv] using ht
  unfold secantAverage
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hv1))).mpr
  nlinarith [htv]

end HlawkaSchatten.AboveExponent
