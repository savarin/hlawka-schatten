/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.ActualAllDNormalization
public import HlawkaSchatten.AboveExponent.Geometry.MainAbsoluteFloor

/-! # The absolute input floor without orientation or column premises

The same actual input norms survive the derived signed coordinate
normalization. The original finite floor therefore holds before any
orientation has been selected.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem SharpTriple.own_norm_gt_floor38 {p : ℝ}
    (hp : criticalExponent < p) (hpTop : p ≤ 17 / 4) (X : SharpTriple p) (i : Fin 3) :
    (19 / 50 : ℝ) < lpNorm p (X.inputs i) := by
  obtain ⟨Y, hn, _hb, hw, hD, _hdiag, _hoff, _hhead⟩ :=
    X.exists_all_d_normalization hp hpTop
  have h := Y.input_gt_floor38 hp hpTop hw hD i
  rwa [hn i] at h

end HlawkaSchatten.AboveExponent
