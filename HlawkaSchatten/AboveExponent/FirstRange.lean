/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.FirstCutReciprocalClose
public import HlawkaSchatten.AboveExponent.Comparison.GlobalClose
public import HlawkaSchatten.AboveExponent.Geometry.ActualPhysicalNormalization
public import HlawkaSchatten.AboveExponent.Optimality.BelowThreshold

/-! # The first closed exponent range
Every physical input to the original first99 cells is derived from the same actual sharp triple.
These assembly sources require the complete original native predecessors before compilation.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.FirstRange
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem reciprocal_lower {p : ℝ} (hp : criticalExponent < p) (hpTop : p ≤ 16/5) :
    1/cyclicConstant p ≤ sharpReciprocal p := by
  let X : SharpTriple p := Classical.choice (sharpTriple_nonempty hp)
  have hp4 : p ≤ (17/4 : ℝ) := by linarith only [hpTop]
  obtain ⟨Y,_hn,_hb,hN,hdiag,hoff,hw,hhead,hTV⟩ :=
    X.exists_finite_physical_normalization hp hp4
  exact Checks.first_cut_reciprocal_lower_of_physical_bounds hp hpTop Y
    hN hdiag hoff hw hhead hTV

theorem cyclic_hlawka {p : ℝ} (hp : criticalExponent ≤ p) (hpTop : p ≤ 16/5) (n : ℕ) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p) := by
  rcases lt_or_eq_of_le hp with hstrict | heq
  · exact cyclic_hlawka_of_reciprocal_lower hstrict (reciprocal_lower hstrict hpTop)
  · rw [← heq, cyclicConstant_criticalExponent]
    exact hlawka_at_criticalExponent n

theorem least_constant {p : ℝ} (hp : 2 ≤ p) (hpTop : p ≤ 16/5) {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {C : ℝ | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
      (max 1 (cyclicConstant p)) := by
  by_cases hbelow : p ≤ criticalExponent
  · exact isLeast_max_one_cyclicConstant_below hp hbelow hn
  · exact isLeast_max_one_cyclicConstant_of_admissible (by linarith only [hp]) hn
      (cyclic_hlawka (le_of_not_ge hbelow) hpTop n)

end HlawkaSchatten.AboveExponent.FirstRange
