module

public import HlawkaSchatten.AboveExponent.UpperRay.PairRelativeIdentity

/-! Original Q7 actual norm-secant and exact remainder sum; no free moment model. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Calculus

theorem powerGradient_abs_upper {p x R : ℝ} (hp : 2 < p) (hx : |x| ≤ R) :
    |powerGradient p x| ≤ R ^ (p - 1) := by
  have he : |powerGradient p x| = |x| ^ (p - 1) := by
    rw [powerGradient, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (p - 2))]
    have h := Real.rpow_add_one' (abs_nonneg x) (show p - 2 + 1 ≠ 0 by linarith only [hp])
    rw [show p - 2 + 1 = p - 1 by ring] at h
    exact h.symm
  rw [he]
  exact Real.rpow_le_rpow (abs_nonneg x) hx (by linarith : 0 ≤ p - 1)

theorem power_difference_upper_of_abs_bound {p x y R : ℝ} (hp : 2 < p) (hx : |x| ≤ R) :
    |x| ^ p - |y| ^ p ≤ p * R ^ (p - 1) * |x - y| := by
  have hTaylor := abs_rpow_eq_linear_add_powerRemainder hp y x
  have hH := powerRemainder_nonneg (by linarith : 1 ≤ p) y x
  have hpositive : 0 ≤ p * powerRemainder p y x * (y - x) ^ 2 := by
    exact mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) hH) (sq_nonneg _)
  have hgrad := powerGradient_abs_upper hp hx
  have hprod : powerGradient p x * (x - y) ≤ R ^ (p - 1) * |x - y| := by
    calc
      _ ≤ |powerGradient p x * (x - y)| := le_abs_self _
      _ = |powerGradient p x| * |x - y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hgrad (abs_nonneg _)
  have hpProd := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ p)
  change |y| ^ p = |x| ^ p + p * powerGradient p x * (y - x) +
    p * powerRemainder p y x * (y - x) ^ 2 at hTaylor
  nlinarith only [hTaylor, hpositive, hpProd]

theorem pair_relative_secant_gap {p b C r v0 v1 R : ℝ} (hp : 2 < p) (hb : 0 < b) (hC : 0 < C)
    (hr : 0 ≤ r) (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) (hv0 : |v0| ≤ R) (hv1 : |v1| ≤ R) :
    1 - b / C ≤ R ^ (p - 1) * (|v0 - r * b| + |v1 - r * b|) /
      pairChordAverage p (b / C) := by
  have hp0 : 0 < p := by linarith
  have hx : 0 < b / C := div_pos hb hC
  have hQ : 0 < pairChordAverage p (b / C) := (Real.rpow_pos_of_pos hx ((p - 1) / 2)).trans_le
    (pairChordAverage_ge_power (by linarith : 2 ≤ p) hx)
  have h0 := power_difference_upper_of_abs_bound (y := r * b) hp hv0
  have h1 := power_difference_upper_of_abs_bound (y := r * b) hp hv1
  rw [abs_of_nonneg (mul_nonneg hr hb.le)] at h0 h1
  have hrel := pair_relative_power_sum hp0 hb hC hr hunit
  have hQn := pairChordAverage_normalization hp hx
  apply (le_div_iff₀ hQ).mpr
  by_contra h
  have hpos := mul_pos hp0 (sub_pos.mpr (lt_of_not_ge h))
  nlinarith only [h0, h1, hrel, hactual, hQn, hpos]

theorem pair_relative_remainder_sum {p b C r v0 v1 : ℝ} (hp : 2 < p) (hb : 0 < b) (hC : 0 < C)
    (hr : 0 ≤ r) (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) :
    let x := b / C
    let Q := pairChordAverage p x
    let z0 := v0 - r * b
    let z1 := v1 - r * b
    powerRemainder p v0 (r * b) * z0 ^ 2 + powerRemainder p v1 (r * b) * z1 ^ 2 =
      (1 - x) * Q - (r * C) ^ (p - 1) * x ^ (p - 1) * (z0 + z1) := by
  have hid := pair_relative_defect_identity hp hb hC hr hunit hactual
  have hs := pair_relative_support (by linarith : 1 < p) hb hC hr hunit (v0 := v0) (v1 := v1)
  rw [hs] at hid
  have hx : 0 < b / C := div_pos hb hC
  have hQ : 0 < pairChordAverage p (b / C) := (Real.rpow_pos_of_pos hx ((p - 1) / 2)).trans_le
    (pairChordAverage_ge_power (by linarith : 2 ≤ p) hx)
  let x : ℝ := b / C
  let Q : ℝ := pairChordAverage p x
  let T : ℝ := (v0 - r * b) + (v1 - r * b)
  let A : ℝ := powerRemainder p v0 (r * b) * (v0 - r * b) ^ 2 +
    powerRemainder p v1 (r * b) * (v1 - r * b) ^ 2
  let alpha : ℝ := (r * C) ^ (p - 1)
  change 1 - x - alpha * T = A / Q + alpha * (x ^ (p - 1) / Q - 1) * T at hid
  change 0 < Q at hQ
  have hm := congrArg (fun z : ℝ => z * Q) hid
  have he : (A / Q + alpha * (x ^ (p - 1) / Q - 1) * T) * Q =
      A + alpha * (x ^ (p - 1) - Q) * T := by
    field_simp [hQ.ne'] <;> ring
  rw [he] at hm
  change A = (1 - x) * Q - alpha * x ^ (p - 1) * T
  nlinarith only [hm]

end HlawkaSchatten.AboveExponent.UpperRay
