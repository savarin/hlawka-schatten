module

public import HlawkaSchatten.AboveExponent.Calculus.PowerRemainder
public import HlawkaSchatten.AboveExponent.Calculus.ChordMoments
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp

/-! The weighted Jensen lower bound used for member curvature in Appendix Q, section 7.
The proof integrates a pointwise power tangent and includes zero first endpoints. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Set MeasureTheory Calculus

theorem rpow_positive_tangent {r z v : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (hv : 0 < v) :
    v ^ r + (r * v ^ r / v) * (z - v) ≤ z ^ r := by
  have hdiv : 0 ≤ z / v := div_nonneg hz hv.le
  have hb := one_add_mul_self_le_rpow_one_add
    (s := z / v - 1) (by linarith : -1 ≤ z / v - 1) hr
  have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hv.le r)
  have hvpow : v ^ r ≠ 0 := (Real.rpow_pos_of_pos hv r).ne'
  have hsum : 1 + (z / v - 1) = z / v := by ring
  have hleft : v ^ r * (1 + r * (z / v - 1)) =
      v ^ r + (r * v ^ r / v) * (z - v) := by
    field_simp [hv.ne']
    <;> ring
  have hright : v ^ r * (z / v) ^ r = z ^ r := by
    rw [Real.div_rpow hz hv.le]
    field_simp [hvpow]
  rw [hsum, hleft, hright] at hm
  exact hm

theorem integral_weighted_affine_tangent (A B x y : ℝ) :
    (∫ t in (0 : ℝ)..1,
      (1 - t) * (A + B * (y + t * (x - y) - (x + 2 * y) / 3))) = A / 2 := by
  have hzero := signedChordMoment_zero (0 : ℝ) 0 0
  have hone := signedChordMoment_zero (0 : ℝ) 0 1
  norm_num [signedChordMoment] at hzero hone
  have he : (fun t : ℝ =>
      (1 - t) * (A + B * (y + t * (x - y) - (x + 2 * y) / 3))) =
      (fun t => (A + B * (y - (x + 2 * y) / 3)) * (1 - t) +
        (B * (x - y)) * ((1 - t) * t)) := by
    funext t
    ring
  have hi0 : IntervalIntegrable
      (fun t : ℝ => (A + B * (y - (x + 2 * y) / 3)) * (1 - t)) volume 0 1 :=
    (by fun_prop : Continuous
      (fun t : ℝ => (A + B * (y - (x + 2 * y) / 3)) * (1 - t))).intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun t : ℝ => (B * (x - y)) * ((1 - t) * t)) volume 0 1 :=
    (by fun_prop : Continuous
      (fun t : ℝ => (B * (x - y)) * ((1 - t) * t))).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hzero, hone]
  ring

theorem powerRemainder_weighted_lower {p x y : ℝ}
    (hp : 3 ≤ p) (hx : 0 ≤ x) (hy : 0 < y) :
    (p - 1) / 2 * ((x + 2 * y) / 3) ^ (p - 2) ≤ powerRemainder p x y := by
  let m : ℝ := (x + 2 * y) / 3
  let r : ℝ := p - 2
  have hm : 0 < m := by dsimp only [m]; linarith
  have hr : 1 ≤ r := by dsimp only [r]; linarith
  have hleft : Continuous (fun t : ℝ =>
      (1 - t) * (m ^ r + (r * m ^ r / m) * (y + t * (x - y) - m))) := by
    fun_prop
  have haff : Continuous (fun t : ℝ => y + t * (x - y)) := by fun_prop
  have hright : Continuous (fun t : ℝ => (1 - t) * |y + t * (x - y)| ^ r) :=
    (continuous_const.sub continuous_id).mul
      (haff.abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ r)))
  have hineq : (∫ t in (0 : ℝ)..1,
      (1 - t) * (m ^ r + (r * m ^ r / m) * (y + t * (x - y) - m))) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * |y + t * (x - y)| ^ r := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _)
    intro t ht
    have hz : 0 ≤ y + t * (x - y) := by
      nlinarith [mul_nonneg ht.1 hx, mul_nonneg (sub_nonneg.mpr ht.2) hy.le]
    rw [abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left (rpow_positive_tangent hr hz hm)
      (sub_nonneg.mpr ht.2)
  have hidentity := integral_weighted_affine_tangent (m ^ r) (r * m ^ r / m) x y
  change (∫ t in (0 : ℝ)..1,
    (1 - t) * (m ^ r + (r * m ^ r / m) * (y + t * (x - y) - m))) = m ^ r / 2 at hidentity
  rw [hidentity] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (by linarith : 0 ≤ p - 1)
  simpa only [powerRemainder, m, r, mul_div_assoc, div_mul_eq_mul_div] using hmul

end HlawkaSchatten.AboveExponent.UpperRay
