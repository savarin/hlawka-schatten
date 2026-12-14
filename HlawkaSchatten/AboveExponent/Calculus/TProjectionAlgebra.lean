/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact original T projection algebra

The projection is an exact change of variables in one actual column.
No new row constraints are imposed on its endpoint data.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def tProjectedPower (r y : ℝ) : ℝ := (y - r) / (1 - r)

/-- The original projected coordinate reconstructs exactly, including r=0. -/
theorem tProjectedPower_reconstruct {r y : ℝ} (hr : r < 1) :
    tProjectedPower r y + (1 - tProjectedPower r y) * r = y := by
  unfold tProjectedPower
  field_simp [(sub_pos.mpr hr).ne']
  <;> ring

/-- Every projected coordinate has its original closed unit domain. -/
theorem tProjectedPower_mem {r y : ℝ} (hr : r < 1) (hry : r ≤ y) (hy : y ≤ 1) :
    tProjectedPower r y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tProjectedPower
  refine ⟨div_nonneg (sub_nonneg.mpr hry) (sub_pos.mpr hr).le, ?_⟩
  exact (div_le_one (sub_pos.mpr hr)).mpr (by linarith only [hy])

/-- The same stationarity difference gives the smaller projected input cap. -/
theorem tProjectedPower_input_cap {r y A : ℝ} (hr : r < 1) (hA : 0 < A)
    (hbound : A * (y - r) ≤ 1 - r) : tProjectedPower r y ≤ 1 / A := by
  unfold tProjectedPower
  apply (div_le_div_iff₀ (sub_pos.mpr hr) hA).mpr
  nlinarith only [hbound]

/-- The original angular budget becomes exactly the projected three-coordinate budget. -/
theorem tProjectedPower_budget {r y0 y1 y2 ell : ℝ} (hr : r < 1)
    (hbudget : ell * y0 + (2 - ell) * (y1 + y2 - r) = 2) :
    ell * tProjectedPower r y0 +
      (2 - ell) * (tProjectedPower r y1 + tProjectedPower r y2) = 2 := by
  unfold tProjectedPower
  have he : (ell * (y0 - r) + (2 - ell) * ((y1 - r) + (y2 - r))) / (1 - r) = 2 := by
    apply (div_eq_iff (sub_pos.mpr hr).ne').mpr
    nlinarith only [hbudget]
  convert! he using 1 <;> ring

end HlawkaSchatten.AboveExponent
