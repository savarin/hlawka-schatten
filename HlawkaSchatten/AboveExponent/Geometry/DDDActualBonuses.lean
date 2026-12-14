/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.DDDRowBonuses
public import HlawkaSchatten.AboveExponent.Geometry.DDDAngularBounds

/-! # Same actual four unit rows pay original floor and peak bonuses -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators

/-- All original actual angular entries keep their nonnegative signs. -/
theorem SharpTriple.ddd_power_rows_nonneg {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0 < stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) (h : Fin 4) (i : Fin 3) : 0 ≤ Y.dddPowerRows h i := by
  have hd := (Y.d_column_dominance hp i i (hw i) (hD i)).1
  fin_cases h
  · change 0 ≤ (stationarityTotal Y.inputs i/Y.pairUnit i i)^(p-1)
    exact Real.rpow_nonneg (div_nonneg (hw i).le hd.le) _
  · change 0 ≤ (|Y.inputUnit 0 i|/Y.pairUnit i i)^(p-1)
    exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hd.le) _
  · change 0 ≤ (|Y.inputUnit 1 i|/Y.pairUnit i i)^(p-1)
    exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hd.le) _
  · change 0 ≤ (|Y.inputUnit 2 i|/Y.pairUnit i i)^(p-1)
    exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hd.le) _

/-- The floor's full plain row bonus is paid by the actual same-head unit masses. -/
theorem SharpTriple.ddd_plain_row_bonus {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0 < stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) (h : Fin 4) :
    1 ≤ ∑ i,Y.dddPowerRows h i^(p/(p-1)) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent,hp]
  have hd (i : Fin 3) := (Y.d_column_dominance hp i i (hw i) (hD i)).1
  exact unit_row_unweighted_power_lower (fun i => Y.pairUnit i i^p) (Y.dddPowerRows h) _
    (fun i => (Y.head_power_domains hp0 i (hd i)).2) (Y.ddd_power_rows_nonneg hp hw hD h)
    (Y.ddd_power_rows_mass hp hw hd h)

/-- The original peak discount is used only after its actual last-head upper bound is supplied. -/
theorem SharpTriple.ddd_discounted_row_bonus {p beta : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0 < stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) (h : Fin 4) (hbeta : Y.pairUnit 2 2^p ≤ beta) :
    1 ≤ min 1 (Y.dddPowerRows h 0^(p/(p-1)))+
      min 1 (Y.dddPowerRows h 1^(p/(p-1)))+beta*Y.dddPowerRows h 2^(p/(p-1)) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent,hp]
  have hd (i : Fin 3) := (Y.d_column_dominance hp i i (hw i) (hD i)).1
  exact unit_row_discounted_power_lower (fun i => Y.pairUnit i i^p) (Y.dddPowerRows h) _ beta
    (fun i => (Y.head_power_domains hp0 i (hd i)).1)
    (fun i => (Y.head_power_domains hp0 i (hd i)).2) (Y.ddd_power_rows_nonneg hp hw hD h)
    (Y.ddd_power_rows_mass hp hw hd h) hbeta

end HlawkaSchatten.AboveExponent
