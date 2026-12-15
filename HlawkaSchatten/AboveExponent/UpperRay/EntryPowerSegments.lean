module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairTableFamilyV2

/-! Closed convex power-segment rules used in the unchanged original entry bootstrap. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_strict_affine_combo {x y M t : ℝ} (hx : x < M) (hy : y < M)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * x + t * y < M := by
  by_cases he : t = 1
  · simpa only [he, sub_self, zero_mul, one_mul, zero_add] using hy
  · have hpos : 0 < 1 - t := by
      have ht' : t < 1 := lt_of_le_of_ne ht.2 he
      linarith only [ht']
    have h0 := mul_lt_mul_of_pos_left hx hpos
    have h1 := mul_le_mul_of_nonneg_left hy.le ht.1
    nlinarith only [h0, h1]

theorem entry_two_power_segment {s a b c M x0 x1 y0 y1 t : ℝ}
    (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (h0 : a * x0 ^ s + b * y0 ^ s + c < M)
    (h1 : a * x1 ^ s + b * y1 ^ s + c < M) (ht : t ∈ Icc (0 : ℝ) 1) :
    a * (x0 + (x1 - x0) * t) ^ s + b * (y0 + (y1 - y0) * t) ^ s + c < M := by
  have hx := (convexOn_rpow hs).2 hx0 hx1 (sub_nonneg.mpr ht.2) ht.1
    (show 1 - t + t = (1 : ℝ) by ring)
  have hy := (convexOn_rpow hs).2 hy0 hy1 (sub_nonneg.mpr ht.2) ht.1
    (show 1 - t + t = (1 : ℝ) by ring)
  simp only [smul_eq_mul] at hx hy
  have hx' := mul_le_mul_of_nonneg_left hx ha
  have hy' := mul_le_mul_of_nonneg_left hy hb
  have hcombo := entry_strict_affine_combo h0 h1 ht
  have hex : x0 + (x1 - x0) * t = (1 - t) * x0 + t * x1 := by ring
  have hey : y0 + (y1 - y0) * t = (1 - t) * y0 + t * y1 := by ring
  rw [hex, hey]
  nlinarith only [hx', hy', hcombo]

theorem entry_theta_lambda_interpolate {W Z C M ell : ℝ}
    (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (h0 : Z + 2 * C < M)
    (h1 : (639 / 1000 : ℝ) * W + Z + (1361 / 1000 : ℝ) * C < M) :
    ell * W + Z + (2 - ell) * C < M := by
  have ht : ell / (639 / 1000 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> norm_num <;> linarith only [hell0, hell]
  have h := entry_strict_affine_combo h0 h1 ht
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
