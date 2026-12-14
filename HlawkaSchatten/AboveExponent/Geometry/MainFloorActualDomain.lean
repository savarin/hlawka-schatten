/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.DDDFloorLengthGuards
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorBoxes
/-! # Actual all-negative original floor domain, without an absolute-floor premise -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

structure MainFloorDomain (n : Fin 3 → ℝ) : Prop where
  units : ∀ j,n j ∈ Set.Icc (0:ℝ) 1
  order01 : n 1 ≤ n 0
  order12 : n 2 ≤ n 1
  small : n 2 ≤ 19/50
  size : 1 ≤ n 0+n 1+n 2
  short12 : (4/25:ℝ) ≤ n 1+n 2
  drift2 : (-19/50:ℝ) ≤ n 2-(19/50)*(n 0+n 1)

/-- Every physical guard is paid by the SAME actual sharp triple and original strict estimates. -/
theorem SharpTriple.main_floor_actual_domain {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ 17/4) (Y : SharpTriple p)
    (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (h01 : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0))
    (h12 : lpNorm p (Y.inputs 2) ≤ lpNorm p (Y.inputs 1))
    (hsmall : lpNorm p (Y.inputs 2) ≤ 19/50) :
    MainFloorDomain (fun j => lpNorm p (Y.inputs j)) := by
  refine ⟨(fun j => ⟨(Y.input_pos j).le,Y.input_le_one j⟩),h01,h12,hsmall,?_,?_,?_⟩
  · simpa only [inputSizeSum] using Y.input_sum_gt_one.le
  · have h := Y.ddd_complementary_input_sum_gt hp hp4 hw hD 0
    simpa [projectionNext,projectionPrev] using h.le
  · have h := Y.input_length_drift_38 hp hp4 2
    simp only [Fin.sum_univ_three] at h
    linarith only [h]

/-- The original closed eight-box cover receives every failed-floor actual domain. -/
theorem MainFloorDomain.exists_original_box {n : Fin 3 → ℝ} (h : MainFloorDomain n) :
    ∃ c : Fin 8,(mainFloorBoxes c).Contains (n 0) (n 1) (n 2) :=
  main_floor_boxes_cover (h.units 0) (h.units 1) ⟨(h.units 2).1,h.small⟩ h.order01

end HlawkaSchatten.AboveExponent
