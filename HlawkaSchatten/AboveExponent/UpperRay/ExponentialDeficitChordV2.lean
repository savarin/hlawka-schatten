module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The integral convexity chord used for the upper-ray reciprocal envelope in Appendix Q3. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Set MeasureTheory

theorem integral_exp_neg_mul (c h : ℝ) (hh : h ≠ 0) :
    (∫ t in (0 : ℝ)..c, Real.exp (-h * t)) = (1 - Real.exp (-c * h)) / h := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hh),
    integral_exp]
  rw [show (-h) * c = (-c) * h by ring]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, inv_neg]
  ring

theorem exp_deficit_chord {c h : ℝ} (hc : 0 ≤ c) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    1 - Real.exp (-c * h) ≤
      h * ((1 - h) * c + h * (1 - Real.exp (-c))) := by
  have hpoint (t : ℝ) : Real.exp (-h * t) ≤ (1 - h) + h * Real.exp (-t) := by
    have hv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-t))
      (sub_nonneg.mpr hh1) hh0.le (by ring : (1 - h) + h = 1)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      mul_neg, neg_mul] using hv
  have hlc : Continuous (fun t : ℝ => Real.exp (-h * t)) := by fun_prop
  have hrc : Continuous (fun t : ℝ => (1 - h) + h * Real.exp (-t)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hc (hlc.intervalIntegrable _ _)
    (hrc.intervalIntegrable _ _) (fun t _ht => hpoint t)
  have hunit := integral_exp_neg_mul c 1 (by norm_num)
  simp only [neg_one_mul, mul_one, div_one] at hunit
  have hright : (∫ t in (0 : ℝ)..c, (1 - h) + h * Real.exp (-t)) =
      (1 - h) * c + h * (1 - Real.exp (-c)) := by
    have hi0 : IntervalIntegrable (fun _ : ℝ => 1 - h) volume 0 c :=
      continuous_const.intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t : ℝ => h * Real.exp (-t)) volume 0 c :=
      (by fun_prop : Continuous (fun t : ℝ => h * Real.exp (-t))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hunit]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [integral_exp_neg_mul c h hh0.ne', hright] at hi
  have hm := mul_le_mul_of_nonneg_left hi hh0.le
  have hcancel : h * ((1 - Real.exp (-c * h)) / h) =
      1 - Real.exp (-c * h) := by field_simp [hh0.ne']
  rw [hcancel] at hm
  exact hm

end HlawkaSchatten.AboveExponent.UpperRay
