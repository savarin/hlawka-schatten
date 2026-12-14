/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.ComparableAngularWeights
public import HlawkaSchatten.AboveExponent.Geometry.DDDAngularBounds

/-! # Actual original DDD comparable angular payment -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators

/-- Original peak total-row positive excess is paid at the SAME actual triple. -/
theorem SharpTriple.ddd_total_positive_excess_le_one {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) : (∑ i,max (Y.dddPowerRows 0 i-1) 0) ≤ 1 := by
  have hy (i : Fin 3) : 0 ≤ Y.dddPowerRows 0 i := by
    have hd := (Y.d_column_dominance hp i i (hw i) (hD i)).1
    change 0 ≤ (stationarityTotal Y.inputs i/Y.pairUnit i i)^(p-1)
    exact Real.rpow_nonneg (div_nonneg (hw i).le hd.le) _
  apply three_entry_positive_excess_le_one _ hy (Y.ddd_total_entry_le_two hp hw hD)
  have hs := Y.ddd_total_sum_lt_five_halves hp hw hD
  linarith only [hs]

/-- Original peak inequality(P) has no actual-mass, floor or peak oracle. -/
theorem SharpTriple.ddd_comparable_angular_nonneg {p r : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) (u : Fin 3 → ℝ) (hr : 0 ≤ r)
    (hu0 : ∀ i,r ≤ u i) (hu1 : ∀ i,u i ≤ (3/2)*r) :
    0 ≤ ∑ i,u i*(1-Y.dddPowerRows 0 i) :=
  comparable_angular_nonneg _ u hr hu0 hu1
    (Y.ddd_total_positive_excess_le_one hp hw hD)
    (Y.ddd_total_sum_lt_five_halves hp hw hD).le

end HlawkaSchatten.AboveExponent
