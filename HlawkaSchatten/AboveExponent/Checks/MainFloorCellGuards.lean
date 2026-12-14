/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorPayloads
public import HlawkaSchatten.AboveExponent.Checks.MainFloorFunctional
/-! # The literal complete floor payload pays every mixture coefficient guard -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor

/-- All original admissibility clauses are already finite checked, at every vertex. -/
theorem FloorCellPayload.admissible (cell : FloorCellPayload) (v : Fin cell.vertexCount) :
    (cell.parameters v).Admissible :=
  (FloorParameters.check_sound (cell.bindings v 0)).1

/-- A unit-sum hull has a genuine vertex; no fallback vertex is used. -/
theorem FloorCellPayload.exists_positive_weight (cell : FloorCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1) :
    ∃ v,0<w v := by
  have hs : 0<(∑ v,w v) := by rw [hw];norm_num
  obtain ⟨v,hv,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hw0 v)).mp hs
  exact ⟨v,hpos⟩

/-- The original fixed cell coefficients are nonnegative, paid by the complete finite payload. -/
theorem FloorCellPayload.xyz_real_nonneg (cell : FloorCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (i : Fin 3) : 0 ≤ (cell.xyz i:ℝ) := by
  obtain ⟨v,hv⟩ := cell.exists_positive_weight w hw0 hw
  have h := (cell.admissible v).1 i
  rw [cell.sameXYZ v] at h
  exact_mod_cast h

/-- BOTH and indeed all5 original g-scaled mixing caps are paid by the same cell payload. -/
theorem FloorCellPayload.theta_real_cap (cell : FloorCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (k : Fin 5) (i : Fin 3) : (floorKnotG k:ℝ)*(cell.xyz i:ℝ) ≤ 1 := by
  obtain ⟨v,hv⟩ := cell.exists_positive_weight w hw0 hw
  have h := ((cell.admissible v).2.1 k i).2
  change floorKnotG k*(cell.parameters v).xyz i ≤ 1 at h
  rw [cell.sameXYZ v] at h
  exact_mod_cast h

/-- The three original bonus/multiplier coefficients retain their signs after the SAME mixture. -/
theorem FloorCellPayload.mixed_coefficients_nonneg (cell : FloorCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) :
    0 ≤ (∑ v,w v*((cell.parameters v).d:ℝ)) ∧
      0 ≤ (∑ v,w v*((cell.parameters v).e:ℝ)) ∧
      0 ≤ (∑ v,w v*((cell.parameters v).f:ℝ)) := by
  refine ⟨?_,?_,?_⟩
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (hw0 v)
      (by exact_mod_cast (cell.admissible v).2.2.1)
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (hw0 v)
      (by exact_mod_cast (cell.admissible v).2.2.2.1)
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (hw0 v)
      (by exact_mod_cast (cell.admissible v).2.2.2.2.1)

end HlawkaSchatten.AboveExponent.Checks.MainFloor
