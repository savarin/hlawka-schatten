/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationUnitCoordinates
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHolderInterpolation
/-! # The original opposite-sign normalized frame from the actual sharp triple -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_opposite_ordered_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hminus : X.pairUnit (projectionPrev k) m ≤ -(69 / 100 : ℝ))
    (horder : -X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m) :
    let b := X.pairUnit (projectionNext k) m
    let t := -X.pairUnit (projectionPrev k) m / b
    let x := -X.inputUnit (projectionNext k) m / b
    let y := X.inputUnit (projectionPrev k) m / b
    0 < b ∧ (69 / 100 : ℝ) ≤ t ∧ t ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧
      (2 - sharpReciprocal p) * (x ^ (p - 1) + y ^ (p - 1)) = 1 + t ^ (p - 1) ∧
      lpNorm p (stationarityPair X.inputs (projectionNext k)) +
        t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) =
          lpNorm p (X.inputs (projectionNext k)) * x + lpNorm p (X.inputs (projectionPrev k)) * y := by
  let b := X.pairUnit (projectionNext k) m
  let c := -X.pairUnit (projectionPrev k) m
  let t := c / b
  let x := -X.inputUnit (projectionNext k) m / b
  let y := X.inputUnit (projectionPrev k) m / b
  have hb : 0 < b := by dsimp only [b]; linarith only [hplus]
  have hc : 0 < c := by dsimp only [c]; linarith only [hminus]
  have hb1 : b ≤ 1 := (le_abs_self b).trans (separation_pair_unit_abs_le_one hp X (projectionNext k) m)
  have hs := separation_opposite_heavy_inputs hp X k m hplus hminus
  have hui : 0 < -X.inputUnit (projectionNext k) m := by
    have hu := div_neg_of_neg_of_pos hs.1 (X.input_pos (projectionNext k))
    change X.inputUnit (projectionNext k) m < 0 at hu
    linarith only [hu]
  have huj : 0 < X.inputUnit (projectionPrev k) m := div_pos hs.2.1 (X.input_pos _)
  have ht0 : (69 / 100 : ℝ) ≤ t := by
    apply (le_div_iff₀ hb).mpr
    dsimp only [c] at *
    nlinarith only [hb1, hminus]
  have ht1 : t ≤ 1 := (div_le_one hb).mpr horder
  have hx : 0 ≤ x := div_nonneg hui.le hb.le
  have hy : 0 ≤ y := div_nonneg huj.le hb.le
  have hpow := separation_opposite_power_identity hp X k m hplus hminus
  have hbp : 0 < b ^ (p - 1) := Real.rpow_pos_of_pos hb _
  have hbudget : (2 - sharpReciprocal p) * (x ^ (p - 1) + y ^ (p - 1)) =
      1 + t ^ (p - 1) := by
    change (2 - sharpReciprocal p) *
      ((-X.inputUnit (projectionNext k) m / b) ^ (p - 1) +
        (X.inputUnit (projectionPrev k) m / b) ^ (p - 1)) = 1 + (c / b) ^ (p - 1)
    rw [Real.div_rpow hui.le hb.le, Real.div_rpow huj.le hb.le, Real.div_rpow hc.le hb.le]
    change (2 - sharpReciprocal p) *
      ((-X.inputUnit (projectionNext k) m) ^ (p - 1) + (X.inputUnit (projectionPrev k) m) ^ (p - 1)) =
        b ^ (p - 1) + c ^ (p - 1) at hpow
    field_simp [hbp.ne']
    nlinarith only [hpow]
  have hi := separation_input_pair_identity X (projectionNext k) m
  have hj := separation_input_pair_identity X (projectionPrev k) m
  have hraw : lpNorm p (stationarityPair X.inputs (projectionNext k)) * b +
      lpNorm p (stationarityPair X.inputs (projectionPrev k)) * c =
        lpNorm p (X.inputs (projectionNext k)) * (-X.inputUnit (projectionNext k) m) +
          lpNorm p (X.inputs (projectionPrev k)) * X.inputUnit (projectionPrev k) m := by
    dsimp only [b, c]
    nlinarith only [hi, hj]
  have hobj : lpNorm p (stationarityPair X.inputs (projectionNext k)) +
      t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) =
        lpNorm p (X.inputs (projectionNext k)) * x + lpNorm p (X.inputs (projectionPrev k)) * y := by
    dsimp only [t, x, y]
    field_simp [hb.ne']
    nlinarith only [hraw]
  exact ⟨hb, ht0, ht1, hx, hy, hbudget, hobj⟩

end HlawkaSchatten.AboveExponent.UpperRay
