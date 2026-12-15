module

public import HlawkaSchatten.AboveExponent.UpperRay.PairChordAverageV3

/-! Original Q7 identity(14) for actual unit pair coordinates, including reference-coincident heads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Calculus

theorem nonnegative_power_mul_self {p u : ℝ} (hp : 1 < p) (hu : 0 ≤ u) :
    u ^ (p - 1) * u = u ^ p := by
  have h := Real.rpow_add_one' hu (show p - 1 + 1 ≠ 0 by linarith only [hp])
  rw [show p - 1 + 1 = p by ring] at h
  exact h.symm

theorem pair_relative_power_sum {p b C r : ℝ} (hp : 0 < p) (hb : 0 < b) (hC : 0 < C)
    (hr : 0 ≤ r) (hunit : C ^ p + 2 * (r * C) ^ p = 1) :
    b ^ p + 2 * (r * b) ^ p = (b / C) ^ p := by
  rw [Real.div_rpow hb.le hC.le]
  apply (eq_div_iff (Real.rpow_pos_of_pos hC p).ne').mpr
  calc
    _ = b ^ p * (C ^ p + 2 * (r * C) ^ p) := by
      rw [Real.mul_rpow hr hb.le, Real.mul_rpow hr hC.le]
      ring
    _ = _ := by rw [hunit, mul_one]

theorem pair_relative_support {p b C r v0 v1 : ℝ} (hp : 1 < p) (hb : 0 < b) (hC : 0 < C)
    (hr : 0 ≤ r) (hunit : C ^ p + 2 * (r * C) ^ p = 1) :
    1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1)) =
      1 - b / C - (r * C) ^ (p - 1) * ((v0 - r * b) + (v1 - r * b)) := by
  let x : ℝ := b / C
  have hbC : b = C * x := by dsimp only [x]; field_simp [hC.ne']
  have hhead : C ^ (p - 1) * b + 2 * (r * C) ^ (p - 1) * (r * b) = x := by
    calc
      _ = (C ^ (p - 1) * C + 2 * ((r * C) ^ (p - 1) * (r * C))) * x := by rw [hbC]; ring
      _ = (C ^ p + 2 * (r * C) ^ p) * x := by
        rw [nonnegative_power_mul_self hp hC.le, nonnegative_power_mul_self hp (mul_nonneg hr hC.le)]
      _ = x := by rw [hunit, one_mul]
  dsimp only [x] at hhead
  nlinarith only [hhead]

theorem pair_relative_defect_identity {p b C r v0 v1 : ℝ} (hp : 2 < p) (hb : 0 < b) (hC : 0 < C)
    (hr : 0 ≤ r) (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) :
    let x := b / C
    let Q := pairChordAverage p x
    let z0 := v0 - r * b
    let z1 := v1 - r * b
    1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1)) =
      (powerRemainder p v0 (r * b) * z0 ^ 2 + powerRemainder p v1 (r * b) * z1 ^ 2) / Q +
        (r * C) ^ (p - 1) * (x ^ (p - 1) / Q - 1) * (z0 + z1) := by
  let x : ℝ := b / C
  let Q : ℝ := pairChordAverage p x
  let z0 : ℝ := v0 - r * b
  let z1 : ℝ := v1 - r * b
  let A : ℝ := powerRemainder p v0 (r * b) * z0 ^ 2 + powerRemainder p v1 (r * b) * z1 ^ 2
  have hp0 : 0 < p := by linarith
  have hx : 0 < x := div_pos hb hC
  have hQ : 0 < Q := (Real.rpow_pos_of_pos hx ((p - 1) / 2)).trans_le
    (pairChordAverage_ge_power (by linarith : 2 ≤ p) hx)
  have hQnorm : p * (1 - x) * Q = 1 - x ^ p := pairChordAverage_normalization hp hx
  have hrelative : b ^ p + 2 * (r * b) ^ p = x ^ p := pair_relative_power_sum hp0 hb hC hr hunit
  have hrb : 0 ≤ r * b := mul_nonneg hr hb.le
  have h0 := abs_rpow_eq_linear_add_powerRemainder hp v0 (r * b)
  have h1 := abs_rpow_eq_linear_add_powerRemainder hp v1 (r * b)
  rw [abs_of_nonneg hrb] at h0 h1
  have hgrad : (r * b) ^ (p - 2) * (r * b) = (r * b) ^ (p - 1) := by
    have h := Real.rpow_add_one' hrb (show p - 2 + 1 ≠ 0 by linarith only [hp])
    rw [show p - 2 + 1 = p - 1 by ring] at h
    exact h.symm
  rw [hgrad] at h0 h1
  change |v0| ^ p = (r * b) ^ p + p * (r * b) ^ (p - 1) * z0 +
    p * powerRemainder p v0 (r * b) * z0 ^ 2 at h0
  change |v1| ^ p = (r * b) ^ p + p * (r * b) ^ (p - 1) * z1 +
    p * powerRemainder p v1 (r * b) * z1 ^ 2 at h1
  have hA : A = (1 - x) * Q - (r * b) ^ (p - 1) * (z0 + z1) := by
    have he : p * (A - ((1 - x) * Q - (r * b) ^ (p - 1) * (z0 + z1))) = 0 := by
      dsimp only [A]
      nlinarith only [h0, h1, hrelative, hactual, hQnorm]
    have hz := (mul_eq_zero.mp he).resolve_left hp0.ne'
    linarith only [hz]
  have hbeta : (r * b) ^ (p - 1) = (r * C) ^ (p - 1) * x ^ (p - 1) := by
    have he : r * b = (r * C) * x := by dsimp only [x]; field_simp [hC.ne'] <;> ring
    rw [he, Real.mul_rpow (mul_nonneg hr hC.le) hx.le]
  change _ = A / Q + (r * C) ^ (p - 1) * (x ^ (p - 1) / Q - 1) * (z0 + z1)
  rw [pair_relative_support (by linarith : 1 < p) hb hC hr hunit]
  change 1 - x - (r * C) ^ (p - 1) * (z0 + z1) = _
  rw [hbeta] at hA
  rw [hA]
  field_simp [hQ.ne'] <;> ring

end HlawkaSchatten.AboveExponent.UpperRay
