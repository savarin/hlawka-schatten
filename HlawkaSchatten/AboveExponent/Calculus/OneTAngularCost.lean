/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTAngularGeometry

/-!
# The original two-sided angular cost contradiction

The linear and quadratic angular signs come from the same exact power
identity. Neither the actual normalized cost nor the side bound is replaced.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem weighted_min {i j w A B : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hsum : 2 * w ≤ i + j) :
    w * (A + B - |A - B|) ≤ i * A + j * B := by
  rcases le_total A B with hAB | hBA
  · rw [abs_of_nonpos (sub_nonpos.mpr hAB)]
    have h1 := mul_nonneg hj (sub_nonneg.mpr hAB)
    have h2 := mul_le_mul_of_nonneg_right hsum hA
    nlinarith only [h1, h2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hBA)]
    have h1 := mul_nonneg hi (sub_nonneg.mpr hBA)
    have h2 := mul_le_mul_of_nonneg_right hsum hB
    nlinarith only [h1, h2]

/-- The original angular power identity, two-deficit weight and strict side comparison contradict the cost upper. -/
theorem oneT_angular_cost_contradiction {s x g z L k i j w D : ℝ} (hs : 2 ≤ s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzg : z ≤ g)
    (hangular : x ^ s + g ^ s = 1 + z ^ s)
    (hkL : k ≤ L) (hw : 0 ≤ w) (hwk : w < k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hsum : 2 * w ≤ i + j) (hD : 0 < D)
    (hupper : (x - z) * (L - (k - i) * (1 - x)) +
      (g - z) * (L - (k - j) * (1 - g)) ≤ L * (1 - z) - D)
    (hside : ((k - w) * (1 + z) - L + w * |x - g|) *
      ((1 - z) ^ 2 - |x - g| ^ 2) < 2 * (1 + z) * D) : False := by
  let u := x + g - 1 - z
  let O := x ^ 2 + g ^ 2 - 1 - z ^ 2
  let f := |x - g|
  let B := (k - w) * (1 + z) - L + w * f
  rcases oneT_angular_geometry hs hx hg hz hzx hzg hangular with
    ⟨hu, hO, hf, hAsum, hAdiff, hId⟩
  change 0 ≤ u at hu
  change 0 ≤ O at hO
  have hf1 : f ≤ 1 := by dsimp only [f]; linarith only [hf, hz]
  have hwf : w * f < L := by
    have hh := mul_le_mul_of_nonneg_left hf1 hw
    nlinarith only [hh, hwk, hkL]
  have hA1 := mul_nonneg (sub_nonneg.mpr hzx) (sub_nonneg.mpr hx.2)
  have hA2 := mul_nonneg (sub_nonneg.mpr hzg) (sub_nonneg.mpr hg.2)
  have hweighted := weighted_min hi hj hA1 hA2 hsum
  rw [hAsum, hAdiff] at hweighted
  change w * ((1 + z) * u - O - f * u) ≤
    i * ((x - z) * (1 - x)) + j * ((g - z) * (1 - g)) at hweighted
  have hcost : (x - z) * (L - (k - i) * (1 - x)) +
      (g - z) * (L - (k - j) * (1 - g)) =
      L * (1 - z) - (k * (1 + z) - L) * u + k * O +
        i * ((x - z) * (1 - x)) + j * ((g - z) * (1 - g)) := by
    dsimp only [u, O]
    ring
  have hmain : D ≤ B * u - (k - w) * O := by
    dsimp only [B]
    nlinarith only [hupper, hcost, hweighted]
  by_cases hB : B ≤ 0
  · have hBu := mul_nonpos_of_nonpos_of_nonneg hB hu
    have hKO := mul_nonneg (sub_nonneg.mpr hwk.le) hO
    nlinarith only [hmain, hD, hBu, hKO]
  · have hBpos : 0 < B := lt_of_not_ge hB
    have hm := mul_le_mul_of_nonneg_left hmain (by linarith only [hz] : 0 ≤ 2 * (1 + z))
    change 2 * (1 + z) * u = (1 - z) ^ 2 - f ^ 2 + 2 * O - u ^ 2 at hId
    have hid : 2 * (1 + z) * (B * u - (k - w) * O) =
        B * ((1 - z) ^ 2 - f ^ 2) - 2 * (L - w * f) * O - B * u ^ 2 := by
      dsimp only [B]
      linear_combination ((k - w) * (1 + z) - L + w * f) * hId
    have hcorr := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hwf).le) hO
    have hsq := mul_nonneg hBpos.le (sq_nonneg u)
    change B * ((1 - z) ^ 2 - f ^ 2) < 2 * (1 + z) * D at hside
    nlinarith only [hm, hid, hcorr, hsq, hside]

end HlawkaSchatten.AboveExponent
