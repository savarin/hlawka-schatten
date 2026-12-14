/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell000
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell001
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell002
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell003
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell004
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell005
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell006
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell007
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell008
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell009
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell010
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell011
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell012
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell013
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell014
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell015
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell016
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell017
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell018
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell019
public import HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell020

/-! # Every original closed LOW box excludes its actual one-positive-column data -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The complete original21-box union, with no default or omitted boundary. -/
theorem SharpTriple.no_ordered_one_t_low {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i,0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (horder : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0)) : False := by
  have hdom := Y.main_low_actual_domain hp hp3 hw hD0 hD1 hT hhead horder
  obtain ⟨c,hbox⟩ := hdom.exists_original_box
  fin_cases c
  · exact Geometry.MainLowDispatch.Cell000.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell001.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell002.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell003.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell004.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell005.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell006.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell007.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell008.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell009.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell010.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell011.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell012.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell013.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell014.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell015.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell016.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell017.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell018.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell019.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell020.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox

/-- The original simultaneous permutation and own-norm transport are paid internally. -/
theorem SharpTriple.no_one_t_low {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (X : SharpTriple p) (k : Fin 3) (hw : ∀ m,0 < stationarityTotal X.inputs m)
    (hT : X.IsTColumn k k) (hD : ∀ m,m≠k → X.IsDColumn m m)
    (hhead : stationarityTotal X.inputs k < X.pairUnit k k) : False := by
  obtain ⟨e,Y,he,hYi,hYn,hYb,hyw,hyD0,hyD1,hyT,hyhead,hyorder,rest⟩ :=
    X.exists_low_one_t_ordered_domain hp hp3 k hw hT hD hhead
  exact Y.no_ordered_one_t_low hp hp3 hyw hyD0 hyD1 hyT hyhead hyorder

end HlawkaSchatten.AboveExponent
