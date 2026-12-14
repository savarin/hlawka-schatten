/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakPayloads
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFunctional
/-! # Every original peak coefficient guard survives the SAME length-hull mixture -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open Checks.MainLow

theorem PeakCellPayload.admissible (cell : PeakCellPayload) (v : Fin cell.vertexCount) :
    (cell.parameters v).Admissible :=
  (PeakParameters.check_sound (cell.bindings v 0)).1

theorem PeakCellPayload.exists_positive_weight (cell : PeakCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1) : ∃ v,0<w v := by
  have hs : 0<(∑ v,w v) := by rw [hw];norm_num
  obtain ⟨v,hv,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hw0 v)).mp hs
  exact ⟨v,hpos⟩

theorem PeakCellPayload.xyz_real_nonneg (cell : PeakCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1) (i : Fin 3) :
    0 ≤ (cell.xyz i:ℝ) := by
  obtain ⟨v,hv⟩ := cell.exists_positive_weight w hw0 hw
  have h := (cell.admissible v).1 i
  rw [cell.sameXYZ v] at h
  exact_mod_cast h

theorem PeakCellPayload.theta_real_cap (cell : PeakCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (k : Fin 5) (i : Fin 3) : (curveKnotL k:ℝ)*(cell.xyz i:ℝ) ≤ 1 := by
  obtain ⟨v,hv⟩ := cell.exists_positive_weight w hw0 hw
  have h := ((cell.admissible v).2.1 k i).2
  change curveKnotL k*(cell.parameters v).xyz i ≤ 1 at h
  rw [cell.sameXYZ v] at h
  exact_mod_cast h

theorem PeakCellPayload.mixed_d_nonneg (cell : PeakCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (i : Fin 3) :
    0 ≤ ∑ v,w v*((cell.parameters v).d i:ℝ) :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hw0 v)
    (by exact_mod_cast (cell.admissible v).2.2.1 i)

theorem PeakCellPayload.mixed_e_nonneg (cell : PeakCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (j : Fin 4) :
    0 ≤ ∑ v,w v*((cell.parameters v).e j:ℝ) :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hw0 v)
    (by exact_mod_cast (cell.admissible v).2.2.2.2.1 j)

/-- The full original pairwise ratio guard survives the SAME hull weights, including all-zero multipliers. -/
theorem PeakCellPayload.mixed_d_comparable (cell : PeakCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (i j : Fin 3) :
    2*(∑ v,w v*((cell.parameters v).d i:ℝ)) ≤ 3*(∑ v,w v*((cell.parameters v).d j:ℝ)) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun v _ =>
    mul_le_mul_of_nonneg_left
      (show 2*((cell.parameters v).d i:ℝ) ≤ 3*((cell.parameters v).d j:ℝ) by
        exact_mod_cast (cell.admissible v).2.2.2.1 i j) (hw0 v)
  calc
    _ = ∑ v,w v*(2*((cell.parameters v).d i:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ ∑ v,w v*(3*((cell.parameters v).d j:ℝ)) := h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

end HlawkaSchatten.AboveExponent.Checks.MainPeak
