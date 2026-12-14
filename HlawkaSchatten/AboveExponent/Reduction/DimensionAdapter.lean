/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.Defs
public import HlawkaSchatten.DiagonalConstruction.DimensionReduction

/-!
# The cost inequality in every finite real coordinate dimension

The hypothesis is a bound for every triple in three real coordinates.
The existing sparsification theorem then supplies the same constant in
every finite dimension, before an extra coordinate is used in a variation.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten.DiagonalConstruction

/-- The same positive reciprocal cost bound passes from three coordinates to any finite type. -/
theorem cost_bound_of_fin_three {p l : ℝ} (hp : 1 < p) (hl : 0 < l) (hl1 : l < 1)
    (h3 : ∀ x y z : Fin 3 → ℝ, pairSizeSum (lpNorm p) x y z ≤
      (2 - l) * inputSizeSum (lpNorm p) x y z + l * lpNorm p (x + y + z))
    {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    pairSizeSum (lpNorm p) x y z ≤
      (2 - l) * inputSizeSum (lpNorm p) x y z + l * lpNorm p (x + y + z) := by
  have hK : (1 : ℝ) / 2 ≤ 1 / l := by
    have hOne : (1 : ℝ) ≤ 1 / l := (le_div_iff₀ hl).mpr (by linarith)
    linarith
  have hFin := (hlawka_iff_cost (lpNorm p : (Fin 3 → ℝ) → ℝ) hl).mpr h3
  have hAll := real_bound_of_fin_three (ι := ι) hp hK hFin
  exact (hlawka_iff_cost (lpNorm p : (ι → ℝ) → ℝ) hl).mp hAll x y z

end HlawkaSchatten.AboveExponent
