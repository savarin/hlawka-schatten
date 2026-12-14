/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorPayloadExclusion
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorActualHulls
/-! # Original absolute input floor on the full finite exponent interval -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor

/-- Every failed original .38floor in true own-norm order enters one of the complete closed hulls. -/
theorem SharpTriple.ordered_input_gt_floor38 {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (h01 : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0))
    (h12 : lpNorm p (Y.inputs 2) ≤ lpNorm p (Y.inputs 1)) :
    (19/50:ℝ)<lpNorm p (Y.inputs 2) := by
  by_contra hnot
  have hd := Y.main_floor_actual_domain hp hp4 hw hD h01 h12 (le_of_not_gt hnot)
  obtain ⟨c,w,hw0,hs,hn⟩ := hd.exists_original_hull
  exact Y.not_floor_cell_payload hp hp4 hw hD (floorCellPayloads c) w hw0 hs hn

/-- True simultaneous permutation discharges the norm order while preserving every actual D column. -/
theorem SharpTriple.input_gt_floor38 {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) : (19/50:ℝ)<lpNorm p (Y.inputs i) := by
  obtain ⟨e,h12,h01⟩ := three_norms_ordered_permutation (fun j => lpNorm p (Y.inputs j))
  obtain ⟨Z,hinputs,hn,hpairs,hheads,htotal,hZD,hZT⟩ := Y.exists_reindexed e
  have hwZ (j : Fin 3) : 0<stationarityTotal Z.inputs j := by rw [htotal];exact hw (e j)
  have hDZ (j : Fin 3) : Z.IsDColumn j j := (hZD j j).2 (hD (e j))
  have ho1 : lpNorm p (Z.inputs 1) ≤ lpNorm p (Z.inputs 0) := by rw [hn,hn];exact h01
  have ho2 : lpNorm p (Z.inputs 2) ≤ lpNorm p (Z.inputs 1) := by rw [hn,hn];exact h12
  have hmin (j : Fin 3) : lpNorm p (Z.inputs 2) ≤ lpNorm p (Z.inputs j) := by
    fin_cases j
    · exact ho2.trans ho1
    · exact ho2
    · exact le_rfl
  have h := (Z.ordered_input_gt_floor38 hp hp4 hwZ hDZ ho1 ho2).trans_le (hmin (e.symm i))
  rwa [hn,e.apply_symm_apply] at h

end HlawkaSchatten.AboveExponent
