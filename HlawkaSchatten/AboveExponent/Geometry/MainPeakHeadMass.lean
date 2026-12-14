/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainPeakPayloadExclusion
public import HlawkaSchatten.AboveExponent.Geometry.MainPeakActualHulls
/-! # Every actual unit pair head exceeds the original .68 complement mass -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainPeak

/-- Put one chosen row last and sort ONLY the other two own norms by simultaneous permutation. -/
theorem exists_peak_ordered_permutation (n : Fin 3 → ℝ) (i : Fin 3) :
    ∃ e : Equiv.Perm (Fin 3),e 2=i ∧ n (e 1) ≤ n (e 0) := by
  let e0 : Equiv.Perm (Fin 3) := Equiv.swap 2 i
  have he0 : e0 2=i := Equiv.swap_apply_left 2 i
  by_cases h : n (e0 1) ≤ n (e0 0)
  · exact ⟨e0,he0,h⟩
  · let e : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans e0
    refine ⟨e,?_,?_⟩
    · simpa only [e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0)
        (by decide : (2:Fin 3)≠1)] using he0
    · simpa only [e,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using (lt_of_not_ge h).le

/-- The complete original closed hulls exclude a failed last head with no order imposed on its own length. -/
theorem SharpTriple.ordered_peak_head_mass {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (horder : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0)) :
    peakDiscountBeta peakDiscountC (1/(p-1)) < Y.pairUnit 2 2^p := by
  by_contra hn
  have hd := Y.main_peak_actual_domain hp hp4 hw hD horder
  obtain ⟨c,w,hw0,hs,hnorm⟩ := hd.exists_original_hull
  exact Y.not_peak_cell_payload hp hp4 hw hD (peakCellPayloads c) w hw0 hs hnorm (le_of_not_gt hn)

/-- All actual diagonal heads satisfy the same strict mass cap after a true simultaneous permutation. -/
theorem SharpTriple.peak_head_mass {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) : 1-(17/25:ℝ)^p < Y.pairUnit i i^p := by
  obtain ⟨e,he,ho⟩ := exists_peak_ordered_permutation (fun j => lpNorm p (Y.inputs j)) i
  obtain ⟨Z,hinputs,hn,hpairs,hheads,htotal,hZD,hZT⟩ := Y.exists_reindexed e
  have hwZ (j : Fin 3) : 0<stationarityTotal Z.inputs j := by rw [htotal];exact hw (e j)
  have hDZ (j : Fin 3) : Z.IsDColumn j j := (hZD j j).2 (hD (e j))
  have horder : lpNorm p (Z.inputs 1) ≤ lpNorm p (Z.inputs 0) := by rw [hn,hn];exact ho
  have h := Z.ordered_peak_head_mass hp hp4 hwZ hDZ horder
  rwa [peak_discount_actual_beta_eq,hheads,he] at h

end HlawkaSchatten.AboveExponent
