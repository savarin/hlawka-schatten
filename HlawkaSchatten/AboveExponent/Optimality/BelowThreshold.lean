/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Foundation.Threshold
public import HlawkaSchatten.AboveExponent.Optimality.Assembly

/-! # The closed lower interval in the sharp-constant statement

The registered constant-one theorem and the actual cyclic witnesses
identify the cyclic maximum throughout the closed lower interval.
This leaf imports that theorem once, without adding it to the finite
certificate or upper-ray module dependencies.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem cyclicConstant_eq_one_below {p : ℝ} (hp : 2 ≤ p) (hpTop : p ≤ criticalExponent) :
    cyclicConstant p = 1 := by
  have hp1 : 1 < p := by linarith only [hp]
  have hA := BelowExponent.hlawka_holds_below_exponent p hp hpTop 3
  exact le_antisymm (cyclicConstant_le_of_real_constant hp1 (n := 3) (by norm_num) hA)
    (one_le_cyclicConstant hp1)

theorem cyclic_hlawka_below {p : ℝ} (hp : 2 ≤ p) (hpTop : p ≤ criticalExponent) (n : ℕ) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p) := by
  rw [cyclicConstant_eq_one_below hp hpTop]
  exact BelowExponent.hlawka_holds_below_exponent p hp hpTop n

theorem isLeast_max_one_cyclicConstant_below {p : ℝ}
    (hp : 2 ≤ p) (hpTop : p ≤ criticalExponent) {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {C : ℝ | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
      (max 1 (cyclicConstant p)) := by
  exact isLeast_max_one_cyclicConstant_of_admissible
    (by linarith only [hp]) hn (cyclic_hlawka_below hp hpTop n)

end HlawkaSchatten.AboveExponent
