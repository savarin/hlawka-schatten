module

public import HlawkaSchatten.AboveExponent.UpperRay.PairCorrectionV2
public import HlawkaSchatten.AboveExponent.UpperRay.PairPowerUpperV2

/-! Original Q7 actual pair quadratic bound before the uniform numerical K budget. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Calculus

theorem pair_relative_quadratic_upper {p b C r v0 v1 R : ℝ} (hp : 2 < p) (hb : 0 < b) (hb1 : b ≤ 1)
    (hC : 0 < C) (hC1 : C ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ (3 / 20 : ℝ))
    (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) (hv0 : |v0| ≤ R) (hv1 : |v1| ≤ R)
    (hR : (3 / 20 : ℝ) < R) :
    let z0 := v0 - r * b
    let z1 := v1 - r * b
    1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1)) ≤
      (R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2 * b ^ ((p - 1) / 2)) +
        (p - 1) * ((3 / 20 : ℝ) * R / b) ^ (p - 1)) * (z0 ^ 2 + z1 ^ 2) := by
  let x : ℝ := b / C
  let Q : ℝ := pairChordAverage p x
  let z0 : ℝ := v0 - r * b
  let z1 : ℝ := v1 - r * b
  let Z : ℝ := z0 ^ 2 + z1 ^ 2
  let H : ℝ := R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2)
  have hx : 0 < x := div_pos hb hC
  have hQ : 0 < Q := (Real.rpow_pos_of_pos hx ((p - 1) / 2)).trans_le
    (pairChordAverage_ge_power (by linarith : 2 ≤ p) hx)
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hs : 0 ≤ p - 1 := by linarith only [hp]
  have hbX : b ≤ x := (le_div_iff₀ hC).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hC1 hb.le])
  have hQb : b ^ ((p - 1) / 2) ≤ Q :=
    (Real.rpow_le_rpow hb.le hbX (by linarith : 0 ≤ (p - 1) / 2)).trans
      (pairChordAverage_ge_power (by linarith : 2 ≤ p) hx)
  have hQsq : b ^ (p - 1) ≤ Q ^ 2 := by
    have he : (b ^ ((p - 1) / 2)) ^ 2 = b ^ (p - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      norm_num only [Nat.cast_ofNat]
      congr 1
      ring
    rw [← he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hb.le _) hQb 2
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hH : 0 ≤ H := div_nonneg (Real.rpow_nonneg hR0 _)
    (mul_nonneg (by linarith : 0 ≤ p) (sq_nonneg _))
  have hrb : 0 ≤ r * b := mul_nonneg hr hb.le
  have hrb1 : r * b ≤ (3 / 20 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hb1 hr
    nlinarith only [h, hr1]
  have hH0 := powerRemainder_pair_upper hp hv0 hrb hrb1 hR
  have hH1 := powerRemainder_pair_upper hp hv1 hrb hrb1 hR
  have hsum := add_le_add (mul_le_mul_of_nonneg_right hH0 (sq_nonneg z0))
    (mul_le_mul_of_nonneg_right hH1 (sq_nonneg z1))
  have hHcoef := div_le_div_of_nonneg_left hH
    (Real.rpow_pos_of_pos hb ((p - 1) / 2)) hQb
  have hmain : (powerRemainder p v0 (r * b) * z0 ^ 2 + powerRemainder p v1 (r * b) * z1 ^ 2) / Q ≤
      (H / b ^ ((p - 1) / 2)) * Z := by
    calc
      _ ≤ (H * z0 ^ 2 + H * z1 ^ 2) / Q := div_le_div_of_nonneg_right hsum hQ.le
      _ = (H / Q) * Z := by dsimp only [Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHcoef hZ
  have hrC : 0 ≤ r * C := mul_nonneg hr hC.le
  have hrC1 : r * C ≤ (3 / 20 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hC1 hr
    nlinarith only [h, hr1]
  have hprod : (r * C) ^ (p - 1) * R ^ (p - 1) ≤ ((3 / 20 : ℝ) * R) ^ (p - 1) := by
    rw [← Real.mul_rpow hrC hR0]
    exact Real.rpow_le_rpow (mul_nonneg hrC hR0)
      (mul_le_mul_of_nonneg_right hrC1 hR0) hs
  have hc0 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hs) (sq_nonneg Q)
  have hc1 := div_le_div_of_nonneg_left
    (mul_nonneg hs (Real.rpow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) hR0) (p - 1)))
    (Real.rpow_pos_of_pos hb (p - 1)) hQsq
  have hc2 : (p - 1) * (r * C) ^ (p - 1) * R ^ (p - 1) / Q ^ 2 ≤
      (p - 1) * ((3 / 20 : ℝ) * R / b) ^ (p - 1) := by
    calc
      _ ≤ (p - 1) * (((3 / 20 : ℝ) * R) ^ (p - 1)) / Q ^ 2 := by convert! hc0 using 1 <;> ring
      _ ≤ (p - 1) * (((3 / 20 : ℝ) * R) ^ (p - 1)) / b ^ (p - 1) := hc1
      _ = _ := by rw [Real.div_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) hR0) hb.le]; ring
  have hcorr := pair_relative_correction_upper hp hb hC hr hunit hactual hv0 hv1
  have hcorrScale := mul_le_mul_of_nonneg_right hc2 hZ
  have hid := pair_relative_defect_identity hp hb hC hr hunit hactual
  change _ = (powerRemainder p v0 (r * b) * z0 ^ 2 + powerRemainder p v1 (r * b) * z1 ^ 2) / Q +
    (r * C) ^ (p - 1) * (x ^ (p - 1) / Q - 1) * (z0 + z1) at hid
  change (r * C) ^ (p - 1) * (x ^ (p - 1) / Q - 1) * (z0 + z1) ≤
    (p - 1) * (r * C) ^ (p - 1) * R ^ (p - 1) * Z / Q ^ 2 at hcorr
  have he : (p - 1) * (r * C) ^ (p - 1) * R ^ (p - 1) * Z / Q ^ 2 =
      ((p - 1) * (r * C) ^ (p - 1) * R ^ (p - 1) / Q ^ 2) * Z := by ring
  rw [he] at hcorr
  rw [hid]
  change _ ≤ (R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2 * b ^ ((p - 1) / 2)) +
    (p - 1) * ((3 / 20 : ℝ) * R / b) ^ (p - 1)) * Z
  have hconvert : H / b ^ ((p - 1) / 2) =
      R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2 * b ^ ((p - 1) / 2)) := by
    dsimp only [H]
    rw [div_div]
  rw [hconvert] at hmain
  nlinarith only [hmain, hcorr, hcorrScale]

end HlawkaSchatten.AboveExponent.UpperRay
