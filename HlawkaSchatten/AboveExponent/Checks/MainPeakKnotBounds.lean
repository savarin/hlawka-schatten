/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFunctional
public import HlawkaSchatten.AboveExponent.Reduction.MainAdjacentKnots
/-! # Original peak g=L orders, fees and closed discount interval -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor

theorem main_peak_adjacent_orders (j : Fin 4) :
    0<(curveKnotL (curveNext j):ℝ) ∧
      (curveKnotL (curveNext j):ℝ) ≤ (curveKnotL j.castSucc:ℝ) ∧ 0<(curveKnotL j.castSucc:ℝ) := by
  fin_cases j <;> norm_num [curveKnotL,curveNext]

theorem main_peak_adjacent_fee (j : Fin 4) :
    ((curveKnotL (curveNext j):ℝ)-(curveKnotL j.castSucc:ℝ))^2/
        (8*min (curveKnotL (curveNext j):ℝ) (curveKnotL j.castSucc:ℝ)) ≤
      (mainKnotFee curveKnotL (curveNext j):ℝ) ∧
    ((curveKnotL (curveNext j):ℝ)-(curveKnotL j.castSucc:ℝ))^2/
        (8*min (curveKnotL (curveNext j):ℝ) (curveKnotL j.castSucc:ℝ)) ≤
      (mainKnotFee curveKnotL j.castSucc:ℝ) := by
  fin_cases j <;> norm_num [curveKnotL,mainKnotFee,twoKnotFee,curveNext]

theorem main_peak_knot_t_mem (k : Fin 5) : floorKnotT k ∈ Set.Icc (4/13:ℝ) (24/41) := by
  fin_cases k <;> norm_num [floorKnotT,mainKnotK,mainKnotR]

end HlawkaSchatten.AboveExponent.Checks.MainPeak
