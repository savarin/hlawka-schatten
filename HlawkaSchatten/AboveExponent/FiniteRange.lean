/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.FirstRange
public import HlawkaSchatten.AboveExponent.Checks.MiddleCutReciprocalClose
public import HlawkaSchatten.AboveExponent.Checks.UpperCutReciprocalClose

/-! # The complete finite exponent range
The original309 guarded cells are discharged in three closed cuts.
The stronger actual .68 off-diagonal cap supplies the original .70 Upper guard as well.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.FiniteRange
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem reciprocal_lower {p : ℝ} (hp : criticalExponent < p) (hpTop : p ≤ 17/4) :
    1/cyclicConstant p ≤ sharpReciprocal p := by
  by_cases hfirst : p ≤ (16/5 : ℝ)
  · exact FirstRange.reciprocal_lower hp hfirst
  · let X : SharpTriple p := Classical.choice (sharpTriple_nonempty hp)
    obtain ⟨Y,_hn,_hb,hN,hdiag,hoff,hw,hhead,hTV⟩ :=
      X.exists_finite_physical_normalization hp hpTop
    by_cases hmiddle : p ≤ (17/5 : ℝ)
    · exact Checks.middle_cut_reciprocal_lower_of_physical_bounds hp
        (le_of_not_ge hfirst) hmiddle Y hN hdiag hoff hw hhead hTV
    · have hTVupper (i : Fin 3) : pairOffNorm p (cyclicCoordinates i
          (fun m => stationarityPair Y.inputs i m/lpNorm p (stationarityPair Y.inputs i))) ≤
          (7/10 : ℝ) := (hTV i).trans (by norm_num : (17/25 : ℝ) ≤ 7/10)
      exact Checks.upper_cut_reciprocal_lower_of_physical_bounds hp
        (le_of_not_ge hmiddle) hpTop Y hN hdiag hoff hw hhead hTVupper

theorem cyclic_hlawka {p : ℝ} (hp : criticalExponent ≤ p) (hpTop : p ≤ 17/4) (n : ℕ) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p) := by
  rcases lt_or_eq_of_le hp with hstrict | heq
  · exact cyclic_hlawka_of_reciprocal_lower hstrict (reciprocal_lower hstrict hpTop)
  · rw [← heq, cyclicConstant_criticalExponent]
    exact hlawka_at_criticalExponent n

theorem least_constant {p : ℝ} (hp : 2 ≤ p) (hpTop : p ≤ 17/4) {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {C : ℝ | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
      (max 1 (cyclicConstant p)) := by
  by_cases hbelow : p ≤ criticalExponent
  · exact isLeast_max_one_cyclicConstant_below hp hbelow hn
  · exact isLeast_max_one_cyclicConstant_of_admissible (by linarith only [hp]) hn
      (cyclic_hlawka (le_of_not_ge hbelow) hpTop n)

end HlawkaSchatten.AboveExponent.FiniteRange
