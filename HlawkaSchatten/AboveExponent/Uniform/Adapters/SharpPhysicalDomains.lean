/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Reduction.SharpData

/-! Actual sharp data supply the unit-power domains of the uniform comparison.
No trial, certificate or physical-payment assumption is introduced here. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem normalized_powerSum {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) :
    powerSum p (fun m => v m / lpNorm p v) = 1 := by
  change (∑ m, |v m / lpNorm p v| ^ p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m, |v m| ^ p) = lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

theorem projectionTotal_eq_stationarityTotal (rows : Fin 3 → Fin 3 → ℝ) :
    projectionTotal rows = stationarityTotal rows := by
  ext m
  simp [projectionTotal, stationarityTotal]

theorem sharp_input_unit_powerSum {p : ℝ} (hp : 0 < p) (X : SharpTriple p) (i : Fin 3) :
    powerSum p (fun m => X.inputs i m / lpNorm p (X.inputs i)) = 1 :=
  normalized_powerSum hp _ (X.input_pos i)

theorem sharp_total_unit_powerSum {p : ℝ} (hp : 0 < p) (X : SharpTriple p) :
    powerSum p (projectionTotal X.inputs) = 1 := by
  rw [projectionTotal_eq_stationarityTotal, powerSum_eq_lpNorm_rpow hp, X.total_one, Real.one_rpow]

theorem sharp_total_nonnegative {p : ℝ} (X : SharpTriple p)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) :
    ∀ m, 0 ≤ projectionTotal X.inputs m := by
  rw [projectionTotal_eq_stationarityTotal]
  exact hW

end HlawkaSchatten.AboveExponent.Uniform
