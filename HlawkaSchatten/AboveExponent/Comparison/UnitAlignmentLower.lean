/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SupportNonnegative
public import HlawkaSchatten.AboveExponent.Geometry.Projection

/-! # The signed unit input has the original minimum-coordinate support reserve -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem alignment_gradient_nonnegative {p x : ℝ} (hp : 2 < p) (hx : 0 ≤ x) :
    powerGradient p x = x^(p-1) := by
  rw [powerGradient, abs_of_nonneg hx,
    ← Real.rpow_add_one' hx (show p-2+1 ≠ 0 by linarith only [hp])]
  congr 1
  ring

theorem unit_signed_support_lower {p u d : ℝ} (hp : 2 < p) (hd : 0 ≤ d) (hdu : d ≤ u)
    (U : Fin 3 → ℝ) (hU : powerSum p U = 1) (i : Fin 3)
    (hdiag : U i ≤ 0) (hother : ∀ m, m ≠ i → 0 ≤ U m) :
    d ≤ ∑ m, powerGradient p (U m)*projectionStar u d i m := by
  have hp0 : 0 < p := by linarith only [hp]
  have hsum : (∑ m : Fin 3, |U m|^p) = 1 := hU
  have hbound (m : Fin 3) : |U m| ≤ 1 := by
    have hh := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (U j)) p)
      (Finset.mem_univ m)
    rw [hsum] at hh
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp0).mp
    simpa only [Real.one_rpow] using hh
  have he (m : Fin 3) : powerGradient p (U m)*projectionStar u d i m =
      (if m=i then d else u)*|U m|^(p-1) := by
    by_cases hm : m=i
    · have hx : U m ≤ 0 := by simpa only [hm] using hdiag
      have hxe : U m = -|U m| := by rw [abs_of_nonpos hx]; ring
      simp only [projectionStar, if_pos hm]
      rw [hxe, powerGradient_neg, alignment_gradient_nonnegative hp (abs_nonneg _)]
      simp only [abs_neg, abs_abs]
      ring
    · have hx := hother m hm
      simp only [projectionStar, if_neg hm]
      rw [alignment_gradient_nonnegative hp hx, abs_of_nonneg hx]
      ring
  have hpoint (m : Fin 3) : d*|U m|^p ≤ powerGradient p (U m)*projectionStar u d i m := by
    have hexp := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (U m)) (hbound m)
      (by linarith only [hp] : 0 ≤ p-1) (by linarith : p-1 ≤ p)
    have hcoeff : d ≤ if m=i then d else u := by
      split_ifs
      · exact le_rfl
      · exact hdu
    calc
      _ ≤ d*|U m|^(p-1) := mul_le_mul_of_nonneg_left hexp hd
      _ ≤ (if m=i then d else u)*|U m|^(p-1) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := (he m).symm
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hpoint m)
  rw [← Finset.mul_sum, hsum, mul_one] at hh
  exact hh

end HlawkaSchatten.AboveExponent
