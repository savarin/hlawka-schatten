/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSamePolynomials
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPowerPhi
public import HlawkaSchatten.AboveExponent.UpperRay.Q3HReciprocalParameters
/-! # Original Q4 same-sign gap and its true affine-C concavity -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def separationLambdaNormalized (h : ℝ) : ℝ :=
  (639 / 1000 : ℝ) * h * (1 + (9 / 100 : ℝ) * (1 - h))

noncomputable def separationSameGap (h n floor t C : ℝ) : ℝ :=
  t * ((7 / 5 : ℝ) + (447 / 500 : ℝ) * n +
    (1 - h) * ((3 / 20 : ℝ) + (53 / 500 : ℝ) * n)) + (1 - t) * floor - C - n +
    n * (separationLambdaNormalized h * separationPowerPhi C +
      ((13 / 4 : ℝ) * h / ((17 / 4 : ℝ) - h)) * separationF t) /
      (2 - separationLambdaNormalized h)

theorem separation_same_parameters {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 ≤ separationLambdaNormalized h ∧ separationLambdaNormalized h ≤ (639 / 1000 : ℝ) ∧
      0 < 2 - separationLambdaNormalized h ∧ 0 < (17 / 4 : ℝ) - h ∧
      0 ≤ (13 / 4 : ℝ) * h / ((17 / 4 : ℝ) - h) ∧
      (13 / 4 : ℝ) * h / ((17 / 4 : ℝ) - h) ≤ 1 := by
  have hL0 : 0 ≤ separationLambdaNormalized h := by
    unfold separationLambdaNormalized
    exact mul_nonneg (mul_nonneg (by norm_num) hh0) (by linarith only [hh1])
  have hL := reciprocal_envelope_linear hh1 (le_refl (separationLambdaNormalized h))
  have hL1 : separationLambdaNormalized h ≤ (639 / 1000 : ℝ) := by linarith only [hL, hh1]
  have hA : 0 < 2 - separationLambdaNormalized h := by linarith only [hL1]
  have hd : 0 < (17 / 4 : ℝ) - h := by linarith only [hh1]
  refine ⟨hL0, hL1, hA, hd, div_nonneg (mul_nonneg (by norm_num) hh0) hd.le, ?_⟩
  exact (div_le_one hd).mpr (by linarith only [hh1])

/-- Multiplication by the ACTUAL positive denominators is exactly the polynomial tested at the nine points. -/
theorem separation_same_gap_poly_identity {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (n floor t C : ℝ) :
    (2 - separationLambdaNormalized h) * ((17 / 4 : ℝ) - h) * separationSameGap h n floor t C =
      separationSamePolynomial n floor t C (separationF t) h := by
  let L := separationLambdaNormalized h
  let d := (17 / 4 : ℝ) - h
  let B := t * ((7 / 5 : ℝ) + (447 / 500 : ℝ) * n +
    (1 - h) * ((3 / 20 : ℝ) + (53 / 500 : ℝ) * n)) + (1 - t) * floor - C - n
  let g := (13 / 4 : ℝ) * h * separationF t
  have hp := separation_same_parameters hh0 hh1
  have hclear (A d B n L phi g : ℝ) (hA : A ≠ 0) (hd : d ≠ 0) :
      A * d * (B + n * (L * phi + g / d) / A) = A * d * B + n * (d * L * phi + g) := by
    field_simp
    <;> ring
  calc
    _ = (2 - L) * d * (B + n * (L * separationPowerPhi C + g / d) / (2 - L)) := by
      dsimp only [L, d, B, g, separationSameGap]
      ring
    _ = (2 - L) * d * B + n * (d * L * separationPowerPhi C + g) :=
      hclear _ _ _ _ _ _ _ hp.2.2.1.ne' hp.2.2.2.1.ne'
    _ = _ := by
      dsimp only [L, d, B, g, separationPowerPhi, separationSamePolynomial, separationLambdaNormalized]

/-- Lower f at one of the ORIGINAL fixed points is paid monotonically by the actual f. -/
theorem separation_same_gap_of_polynomial {h n floor t C f : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hn : 0 ≤ n) (hf : f ≤ separationF t)
    (hpoly : 0 < separationSamePolynomial n floor t C f h) :
    0 < separationSameGap h n floor t C := by
  have he : separationSamePolynomial n floor t C (separationF t) h =
      separationSamePolynomial n floor t C f h + n * (13 / 4 : ℝ) * h * (separationF t - f) := by
    unfold separationSamePolynomial
    ring
  have hm := mul_nonneg (mul_nonneg (mul_nonneg hn (by norm_num : (0 : ℝ) ≤ 13 / 4)) hh0) (sub_nonneg.mpr hf)
  have hactual : 0 < separationSamePolynomial n floor t C (separationF t) h := by
    rw [he]
    linarith only [hpoly, hm]
  have hid := separation_same_gap_poly_identity hh0 hh1 n floor t C
  have hp := separation_same_parameters hh0 hh1
  have hden := mul_pos hp.2.2.1 hp.2.2.2.1
  by_contra hg
  have hm0 := mul_nonpos_of_nonneg_of_nonpos hden.le (le_of_not_gt hg)
  nlinarith only [hid, hactual, hm0]

/-- On each actual linear C piece, the original same-sign lower-minus-upper gap is concave in t. -/
theorem separation_same_gap_branch_concave {h n : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hn : 0 ≤ n) (floor c1 c0 : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun t => separationSameGap h n floor t (c1 * t + c0)) := by
  let L := separationLambdaNormalized h
  let H := (13 / 4 : ℝ) * h / ((17 / 4 : ℝ) - h)
  let k := -1 + n * L * (127 / 100 : ℝ) / (2 - L)
  let a := (7 / 5 : ℝ) + (447 / 500 : ℝ) * n +
    (1 - h) * ((3 / 20 : ℝ) + (53 / 500 : ℝ) * n) - floor + k * c1
  let b := floor - n + n * L * (-(127 / 100 : ℝ) - (81 / 5000 : ℝ)) / (2 - L) + k * c0
  let c := n * H / (2 - L)
  have hp := separation_same_parameters hh0 hh1
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hn hp.2.2.2.2.1) hp.2.2.1.le
  have he (t : ℝ) : separationSameGap h n floor t (c1 * t + c0) = a * t + b + c * separationF t := by
    dsimp only [a, b, c, k, L, H, separationSameGap, separationPowerPhi]
    ring
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hf := separation_f_concave.2 hx hy hu hv huv
  simp only [smul_eq_mul] at hf ⊢
  have hm := mul_le_mul_of_nonneg_left hf hc
  rw [he, he, he]
  have hb := congrArg (fun r : ℝ => r * b) huv
  nlinarith only [hm, hb]

end HlawkaSchatten.AboveExponent.UpperRay
