/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Reduction.MainAdjacentKnots
/-! # Original closed-knot orders, fees and input domains -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent Checks.MainLow

theorem main_floor_knot_orders (j : Fin 4) :
    0<(floorKnotG (curveNext j):ℝ) ∧
      (floorKnotG (curveNext j):ℝ) ≤ (floorKnotG j.castSucc:ℝ) ∧
      0<(floorKnotG j.castSucc:ℝ) ∧
      (curveKnotL (curveNext j):ℝ) ≤ (curveKnotL j.castSucc:ℝ) ∧
      (curveKnotL j.castSucc:ℝ)<2 := by
  fin_cases j <;> norm_num [floorKnotG,curveKnotL,curveNext]

theorem main_floor_adjacent_fee (j : Fin 4) :
    ((floorKnotG (curveNext j):ℝ)-(floorKnotG j.castSucc:ℝ))^2/
        (8*min (floorKnotG (curveNext j):ℝ) (floorKnotG j.castSucc:ℝ)) ≤
      (mainKnotFee floorKnotG (curveNext j):ℝ) ∧
    ((floorKnotG (curveNext j):ℝ)-(floorKnotG j.castSucc:ℝ))^2/
        (8*min (floorKnotG (curveNext j):ℝ) (floorKnotG j.castSucc:ℝ)) ≤
      (mainKnotFee floorKnotG j.castSucc:ℝ) := by
  fin_cases j <;> norm_num [floorKnotG,mainKnotFee,twoKnotFee,curveNext]

theorem main_floor_adjacent_input_caps (j : Fin 4) :
    0<(mainInputCap (curveNext j):ℝ) ∧
      (mainInputCap (curveNext j):ℝ) ≤ (mainInputCap j.castSucc:ℝ) := by
  fin_cases j <;> norm_num [mainInputCap,curveNext]

/-- No added angular guard: the actual original charge pays both endpoint domains. -/
theorem main_floor_actual_input_domain (j : Fin 4) {ell y : ℝ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hell : ell ≤ (curveKnotL j.castSucc:ℝ))
    (hcharge : (2-ell)*y ≤ 1) :
    y ≤ (mainInputCap (curveNext j):ℝ) ∧ y ≤ (mainInputCap j.castSucc:ℝ) := by
  have hcap : y ≤ (mainInputCap (curveNext j):ℝ) := by
    by_cases hj : j=0
    · subst j
      simpa [mainInputCap,curveNext] using hy1
    · have hd : 0<2-(curveKnotL j.castSucc:ℝ) := sub_pos.mpr (main_floor_knot_orders j).2.2.2.2
      have he : (mainInputCap (curveNext j):ℝ)=1/(2-(curveKnotL j.castSucc:ℝ)) := by
        fin_cases j <;> norm_num [mainInputCap,curveKnotL,curveNext] at *
      rw [he]
      apply (le_div_iff₀ hd).mpr
      have h := mul_le_mul_of_nonneg_right (show 2-(curveKnotL j.castSucc:ℝ) ≤ 2-ell by linarith) hy
      nlinarith only [h,hcharge]
  exact ⟨hcap,hcap.trans (main_floor_adjacent_input_caps j).2⟩

end HlawkaSchatten.AboveExponent.Checks.MainFloor
