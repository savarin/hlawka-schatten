/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Cyclic.ReferenceData

/-! # An actual local-trial close gives the cyclic bound in every finite dimension -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

theorem sharpReciprocal_eq_of_reciprocal_lower {p : ℝ} (hp : criticalExponent < p)
    (h : 1/cyclicConstant p ≤ sharpReciprocal p) : sharpReciprocal p = 1/cyclicConstant p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  exact le_antisymm (sharpReciprocal_le_reciprocalCyclic hp1) h

theorem cyclic_hlawka_of_reciprocal_lower {p : ℝ} (hp : criticalExponent < p)
    (h : 1/cyclicConstant p ≤ sharpReciprocal p) {ι : Type*} [Fintype ι] :
    HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) (cyclicConstant p) := by
  have he := sharpReciprocal_eq_of_reciprocal_lower hp h
  have hl := (sharpReciprocal_pos_and_lt_one hp).1
  have hh : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) (1/sharpReciprocal p) :=
    (hlawka_iff_cost (lpNorm p : (ι → ℝ) → ℝ) hl).mpr
      (fun x y z => sharpReciprocal_cost_all hp x y z)
  rw [he] at hh
  simpa only [one_div_one_div] using hh

theorem cyclic_hlawka_of_cost_zero_trial {p tau mu : ℝ} (hp : criticalExponent < p)
    (hmu : 0 < mu) (ht : tau ∈ Icc (1/2 : ℝ) 2) (hcost : cyclicCostPerInput p mu tau = 0)
    (hclose : mu ≤ sharpReciprocal p) {ι : Type*} [Fintype ι] :
    HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) (cyclicConstant p) := by
  have hp2 : 2 < p := by linarith [two_lt_criticalExponent]
  exact cyclic_hlawka_of_reciprocal_lower hp
    ((inv_cyclicConstant_le_of_cost_zero hp2 hmu ht hcost).trans hclose)

end HlawkaSchatten.AboveExponent
