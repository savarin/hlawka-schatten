/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Adapters.PhysicalReciprocalCuts

/-! The original closed physical cut, paid by the uniform same-root comparison. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem middle_cut_reciprocal_lower_of_physical_bounds {p : ℝ} (hpC : criticalExponent < p)
    (hpLo : (16/5 : ℝ) ≤ p) (hpTop : p ≤ (17/5 : ℝ)) (X : SharpTriple p)
    (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    1/cyclicConstant p ≤ sharpReciprocal p := by
  exact Uniform.uniform_middle_cut_reciprocal_lower_of_physical_bounds hpC hpLo hpTop X hN hdiag hother hW hhead hTV

end HlawkaSchatten.AboveExponent.Checks
