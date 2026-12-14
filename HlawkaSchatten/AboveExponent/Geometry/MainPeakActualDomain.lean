/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainPeakBoxes
public import HlawkaSchatten.AboveExponent.Geometry.MainAbsoluteFloor
/-! # Original actual peak domain paid by the completed input floor -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

structure MainPeakDomain (n : Fin 3 → ℝ) : Prop where
  units : ∀ i,n i ∈ Set.Icc (19/50:ℝ) 1
  ordered : n 1 ≤ n 0

/-- Every input lower bound is the actual completed floor, with no peak assumption or circular premise. -/
theorem SharpTriple.main_peak_actual_domain {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (horder : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0)) :
    MainPeakDomain (fun i => lpNorm p (Y.inputs i)) :=
  ⟨(fun i => ⟨(Y.input_gt_floor38 hp hp4 hw hD i).le,Y.input_le_one i⟩),horder⟩

theorem MainPeakDomain.exists_original_box {n : Fin 3 → ℝ} (h : MainPeakDomain n) :
    ∃ c : Fin 6,(mainPeakBoxes c).Contains (n 0) (n 1) (n 2) :=
  main_peak_boxes_cover (h.units 0) (h.units 1) (h.units 2) h.ordered

end HlawkaSchatten.AboveExponent
