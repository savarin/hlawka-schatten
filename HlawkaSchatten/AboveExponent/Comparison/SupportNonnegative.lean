/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport

/-! # Actual positive-length support defects are nonnegative -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus

private theorem support_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : powerSum p (fun m => v m/lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

theorem normSupportDefect_nonneg {p : ℝ} (hp : 2 < p) (v y : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) (hy : 0 < lpNorm p y) : 0 ≤ normSupportDefect p v y := by
  let X := fun m => v m/lpNorm p v
  let Y := fun m => y m/lpNorm p y
  have hX : powerSum p X = 1 := support_normalized_unit (by linarith only [hp]) v hv
  have hY : powerSum p Y = 1 := support_normalized_unit (by linarith only [hp]) y hy
  have he := sum_powerRemainder_eq_unitDefect hp X Y hX hY
  have hpositive : 0 ≤ 1-powerPair p Y X := by
    rw [← he]
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (powerRemainder_nonneg (by linarith only [hp]) _ _) (sq_nonneg _)
  rw [normSupportDefect_eq_normalized hp v y hv hy]
  exact mul_nonneg hv.le hpositive

end HlawkaSchatten.AboveExponent
