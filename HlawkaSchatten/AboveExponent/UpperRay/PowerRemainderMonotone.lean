module

public import HlawkaSchatten.AboveExponent.Comparison.CurvatureIdentities

/-! Monotonicity and the zero-endpoint member bound from Appendix Q, section 7. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Set Calculus

theorem powerRemainder_first_monotone {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    MonotoneOn (fun x : ℝ => powerRemainder p x y) (Ici 0) := by
  intro x0 hx0 x1 hx1 hxx
  have hc (x : ℝ) : Continuous
      (fun t : ℝ => (1 - t) * |y + t * (x - y)| ^ (p - 2)) := by
    have haff : Continuous (fun t : ℝ => y + t * (x - y)) := by fun_prop
    exact (continuous_const.sub continuous_id).mul
      (haff.abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p - 2)))
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hc x0).intervalIntegrable _ _) ((hc x1).intervalIntegrable _ _)
  intro t ht
  have hz0 : 0 ≤ y + t * (x0 - y) := by
    nlinarith [mul_nonneg ht.1 hx0, mul_nonneg (sub_nonneg.mpr ht.2) hy]
  have hz1 : 0 ≤ y + t * (x1 - y) := by
    nlinarith [mul_nonneg ht.1 hx1, mul_nonneg (sub_nonneg.mpr ht.2) hy]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  rw [abs_of_nonneg hz0, abs_of_nonneg hz1]
  apply Real.rpow_le_rpow hz0 _ (by linarith : 0 ≤ p - 2)
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hxx)]

theorem powerRemainder_zero_left {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    powerRemainder p 0 y = (p - 1) * y ^ (p - 2) / p := by
  have h := skewPowerRemainder_zero_left hp hy (0 : ℝ)
  simpa only [skewPowerRemainder, zero_mul, sub_zero] using h

theorem powerRemainder_member_lower {p x y : ℝ}
    (hp : 2 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p - 1) * y ^ (p - 2) / p ≤ powerRemainder p x y := by
  rw [← powerRemainder_zero_left hp hy]
  exact powerRemainder_first_monotone hp hy (le_refl 0) hx hx

theorem powerRemainder_above_reference {p x y : ℝ}
    (hp : 2 < p) (hy : 0 ≤ y) (hxy : y ≤ x) :
    (p - 1) / 2 * y ^ (p - 2) ≤ powerRemainder p x y := by
  calc
    _ = powerRemainder p y y := by rw [powerRemainder_self, abs_of_nonneg hy]
    _ ≤ _ := powerRemainder_first_monotone hp hy hy (hy.trans hxy) hxy

end HlawkaSchatten.AboveExponent.UpperRay
