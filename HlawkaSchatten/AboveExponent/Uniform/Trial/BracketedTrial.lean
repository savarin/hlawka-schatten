/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Cyclic.ReferenceData

/-! The comparison consumes the very same bracketed root whose cost and slope vanish. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

/-- Produced before any actual triple is introduced. This definition asserts no existence. -/
structure BracketedTrial (p lower upper : ℝ) where
  root : ℝ
  multiplier : ℝ
  lower_root : max 0 lower < root
  root_upper : root < upper
  upper_cap : upper < 33 / 250
  multiplier_pos : 0 < multiplier
  multiplier_lt_one : multiplier < 1
  cost_zero : cyclicCostPerInput p multiplier (1 - 2 * root) = 0
  slope_zero : cyclicCostSlope p multiplier (1 - 2 * root) = 0

namespace BracketedTrial

noncomputable def parameter {p lower upper : ℝ} (d : BracketedTrial p lower upper) : ℝ :=
  1 - 2 * d.root

theorem root_pos {p lower upper : ℝ} (d : BracketedTrial p lower upper) : 0 < d.root :=
  (le_max_left 0 lower).trans_lt d.lower_root

theorem bracket {p lower upper : ℝ} (d : BracketedTrial p lower upper) :
    lower < d.root ∧ d.root < upper :=
  ⟨(le_max_right 0 lower).trans_lt d.lower_root, d.root_upper⟩

theorem parameter_mem {p lower upper : ℝ} (d : BracketedTrial p lower upper) :
    d.parameter ∈ Ioo (7 / 10 : ℝ) 1 := by
  have hr0 := d.root_pos
  have hru := d.root_upper.trans d.upper_cap
  dsimp only [parameter]
  constructor <;> linarith

theorem reference_parameter_mem {p lower upper : ℝ} (d : BracketedTrial p lower upper) :
    d.parameter ∈ Ioo (1 / 2 : ℝ) 1 := by
  have ht := d.parameter_mem
  exact ⟨by linarith only [ht.1], ht.2⟩

/-- No minimizer identification or global cyclic branch assertion is used in this bridge. -/
theorem reciprocal_lower {p lower upper : ℝ} (d : BracketedTrial p lower upper)
    (hp : 2 < p) : 1 / cyclicConstant p ≤ d.multiplier := by
  have ht := d.parameter_mem
  dsimp only [parameter] at ht
  exact inv_cyclicConstant_le_of_cost_zero hp d.multiplier_pos
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ d.cost_zero

theorem reference_stationarity {p lower upper : ℝ} (d : BracketedTrial p lower upper)
    (hp : 2 < p) :
    ∀ i m : Fin 3,
      (2 - d.multiplier) * powerGradient p
        (cyclicReference p d.parameter i m / lpNorm p (cyclicReference p d.parameter i)) +
        d.multiplier * powerGradient p
          (stationarityTotal (cyclicReference p d.parameter) m /
            lpNorm p (stationarityTotal (cyclicReference p d.parameter))) =
      powerGradient p
        (stationarityPair (cyclicReference p d.parameter) (projectionNext i) m /
          lpNorm p (stationarityPair (cyclicReference p d.parameter) (projectionNext i))) +
      powerGradient p
        (stationarityPair (cyclicReference p d.parameter) (projectionPrev i) m /
          lpNorm p (stationarityPair (cyclicReference p d.parameter) (projectionPrev i))) :=
  cyclicReference_stationarity hp d.multiplier d.reference_parameter_mem d.cost_zero d.slope_zero

end BracketedTrial
end HlawkaSchatten.AboveExponent.Uniform
