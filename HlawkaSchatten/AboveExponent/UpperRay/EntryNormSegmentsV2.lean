module

public import HlawkaSchatten.DiagonalConstruction.Basic
public import HlawkaSchatten.AboveExponent.UpperRay.EntryPowerSegments

/-! Actual two-coordinate norm proof for the original terminal theta segments. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set DiagonalConstruction

noncomputable def entryWeightedTwoRoot (s a b x y : ℝ) : ℝ :=
  lpNorm s (![a ^ (1 / s) * x, b ^ (1 / s) * y] : Fin 2 → ℝ)

theorem entry_weighted_two_root_power {s a b x y : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entryWeightedTwoRoot s a b x y ^ s = a * x ^ s + b * y ^ s := by
  unfold entryWeightedTwoRoot
  rw [lpNorm_rpow hs]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ha _) hx),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hb _) hy),
    Real.mul_rpow (Real.rpow_nonneg ha _) hx,
    Real.mul_rpow (Real.rpow_nonneg hb _) hy,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  norm_num only [one_div_mul_cancel hs.ne', Real.rpow_one]

theorem entry_weighted_two_root_endpoint {s a b x y c D : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (h : a * x ^ s + b * y ^ s < c * D ^ s) :
    entryWeightedTwoRoot s a b x y < c ^ (1 / s) * D := by
  apply (Real.rpow_lt_rpow_iff (lpNorm_nonneg s _)
    (mul_nonneg (Real.rpow_nonneg hc _) hD) hs).mp
  change entryWeightedTwoRoot s a b x y ^ s < (c ^ (1 / s) * D) ^ s
  rw [entry_weighted_two_root_power hs ha hb hx hy,
    Real.mul_rpow (Real.rpow_nonneg hc _) hD, ← Real.rpow_mul hc,
    one_div_mul_cancel hs.ne', Real.rpow_one]
  exact h

theorem entry_two_power_root_segment {s a b c x0 x1 y0 y1 D0 D1 t : ℝ}
    (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (h0 : a * x0 ^ s + b * y0 ^ s < c * D0 ^ s)
    (h1 : a * x1 ^ s + b * y1 ^ s < c * D1 ^ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    a * (x0 + (x1 - x0) * t) ^ s + b * (y0 + (y1 - y0) * t) ^ s <
      c * (D0 + (D1 - D0) * t) ^ s := by
  have hs0 : 0 < s := by linarith only [hs]
  have hx : 0 ≤ x0 + (x1 - x0) * t := by
    have h0 := mul_nonneg (sub_nonneg.mpr ht.2) hx0
    have h1 := mul_nonneg ht.1 hx1
    nlinarith only [h0, h1]
  have hy : 0 ≤ y0 + (y1 - y0) * t := by
    have h0 := mul_nonneg (sub_nonneg.mpr ht.2) hy0
    have h1 := mul_nonneg ht.1 hy1
    nlinarith only [h0, h1]
  have hD : 0 ≤ D0 + (D1 - D0) * t := by
    have h0 := mul_nonneg (sub_nonneg.mpr ht.2) hD0
    have h1 := mul_nonneg ht.1 hD1
    nlinarith only [h0, h1]
  have he :
      (![a ^ (1 / s) * (x0 + (x1 - x0) * t),
        b ^ (1 / s) * (y0 + (y1 - y0) * t)] : Fin 2 → ℝ) =
      (1 - t) • (![a ^ (1 / s) * x0, b ^ (1 / s) * y0] : Fin 2 → ℝ) +
      t • (![a ^ (1 / s) * x1, b ^ (1 / s) * y1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  have hnorm : entryWeightedTwoRoot s a b (x0 + (x1 - x0) * t) (y0 + (y1 - y0) * t) ≤
      (1 - t) * entryWeightedTwoRoot s a b x0 y0 + t * entryWeightedTwoRoot s a b x1 y1 := by
    unfold entryWeightedTwoRoot
    rw [he]
    simpa only [lpNorm_smul hs0, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] using
      lpNorm_add hs ((1 - t) • (![a ^ (1 / s) * x0, b ^ (1 / s) * y0] : Fin 2 → ℝ))
        (t • (![a ^ (1 / s) * x1, b ^ (1 / s) * y1] : Fin 2 → ℝ))
  have hroot0 := entry_weighted_two_root_endpoint hs0 ha hb hx0 hy0 hc hD0 h0
  have hroot1 := entry_weighted_two_root_endpoint hs0 ha hb hx1 hy1 hc hD1 h1
  have hcombo := entry_strict_affine_combo (sub_neg.mpr hroot0) (sub_neg.mpr hroot1) ht
  have hstrict : entryWeightedTwoRoot s a b (x0 + (x1 - x0) * t) (y0 + (y1 - y0) * t) <
      c ^ (1 / s) * (D0 + (D1 - D0) * t) := by nlinarith only [hnorm, hcombo]
  have hr := Real.rpow_lt_rpow (lpNorm_nonneg s _) hstrict hs0
  change entryWeightedTwoRoot s a b (x0 + (x1 - x0) * t) (y0 + (y1 - y0) * t) ^ s <
    (c ^ (1 / s) * (D0 + (D1 - D0) * t)) ^ s at hr
  rw [entry_weighted_two_root_power hs0 ha hb hx hy,
    Real.mul_rpow (Real.rpow_nonneg hc _) hD, ← Real.rpow_mul hc,
    one_div_mul_cancel hs0.ne', Real.rpow_one] at hr
  exact hr

end HlawkaSchatten.AboveExponent.UpperRay
