/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeFrame
/-! # Actual opposite-sign weighted upper bound, retaining both member norms -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_opposite_scalar_upper {p t z A a b x y : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (hA : (1361 / 1000 : ℝ) ≤ A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hab : z * a ≤ b) (hba : z * b ≤ a)
    (hbudget : A * (x ^ (p - 1) + y ^ (p - 1)) = 1 + t ^ (p - 1)) :
    a * x + b * y ≤ (a + b) * (1 - (13 / 4 : ℝ) / (p - 1) +
      ((13 / 4 : ℝ) / (p - 1)) * separationHolderU0 t z) := by
  have hs : 1 < p - 1 := by linarith only [hp]
  have hA0 : 0 < A := by linarith only [hA]
  have hsum : x ^ (p - 1) + y ^ (p - 1) = (1 + t ^ (p - 1)) / A := by
    apply (eq_div_iff hA0.ne').mpr
    nlinarith only [hbudget]
  have hh := separation_two_entry_holder hs ha hb hx hy
  have hr := separation_conjugate_parameters hp
  have hn := separation_two_norm_ratio hr.1.le hz0 hz1 hab hba
  have hroot : 0 ≤ ((1 + t ^ (p - 1)) / A) ^ (1 / (p - 1)) := by positivity
  have he : (p - 1) / ((p - 1) - 1) = (p - 1) / (p - 2) := by congr 1 <;> ring
  rw [he, hsum] at hh
  have hfinal := separation_holder_interpolated hp ht0 ht1 hz0 hA
  calc
    _ ≤ _ := hh
    _ ≤ (((1 + t ^ (p - 1)) / A) ^ (1 / (p - 1))) *
        (((a + b) / (1 + z)) * lpNorm ((p - 1) / (p - 2)) (![1, z] : Fin 2 → ℝ)) :=
      mul_le_mul_of_nonneg_left hn hroot
    _ = (a + b) * ((((1 + t ^ (p - 1)) / A) ^ (1 / (p - 1))) *
        lpNorm ((p - 1) / (p - 2)) (![1, z] : Fin 2 → ℝ) / (1 + z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (add_nonneg ha hb)

theorem separation_opposite_actual_upper {p z : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hminus : X.pairUnit (projectionPrev k) m ≤ -(69 / 100 : ℝ))
    (horder : -X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m)
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hab : z * lpNorm p (X.inputs (projectionNext k)) ≤ lpNorm p (X.inputs (projectionPrev k)))
    (hba : z * lpNorm p (X.inputs (projectionPrev k)) ≤ lpNorm p (X.inputs (projectionNext k))) :
    let t := -X.pairUnit (projectionPrev k) m / X.pairUnit (projectionNext k) m
    lpNorm p (stationarityPair X.inputs (projectionNext k)) +
      t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) ≤
        (lpNorm p (X.inputs (projectionNext k)) + lpNorm p (X.inputs (projectionPrev k))) *
          (1 - (13 / 4 : ℝ) / (p - 1) +
            ((13 / 4 : ℝ) / (p - 1)) * separationHolderU0 t z) := by
  have hframe := separation_opposite_ordered_frame hp X k m hplus hminus horder
  dsimp only at hframe ⊢
  have hA : (1361 / 1000 : ℝ) ≤ 2 - sharpReciprocal p :=
    (sharp_upper_ray_reciprocal hp).2.2.2.le
  rw [hframe.2.2.2.2.2.2]
  exact separation_opposite_scalar_upper hp (by linarith only [hframe.2.1]) hframe.2.2.1
    hz0 hz1 hA (X.input_pos _).le (X.input_pos _).le hframe.2.2.2.1
    hframe.2.2.2.2.1 hab hba hframe.2.2.2.2.2.1

end HlawkaSchatten.AboveExponent.UpperRay
