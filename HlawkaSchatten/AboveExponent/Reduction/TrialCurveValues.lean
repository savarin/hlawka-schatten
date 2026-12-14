/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Basic.Real.Basic

/-! # The original affine reciprocal upper curve -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

noncomputable def reciprocalCurveAffine (s0 s1 L0 L1 p : ℝ) : ℝ :=
  L0 + (L1 - L0) * (1 / (p - 1) - 1 / s0) / (1 / s1 - 1 / s0)
noncomputable def actualReciprocalUpperCurve (p : ℝ) : ℝ :=
  if p - 1 ≤ 19 / 10 then reciprocalCurveAffine (41 / 24) (19 / 10) (626 / 625) (9457 / 10000) p
  else if p - 1 ≤ 11 / 5 then reciprocalCurveAffine (19 / 10) (11 / 5) (9457 / 10000) (8627 / 10000) p
  else if p - 1 ≤ 13 / 5 then reciprocalCurveAffine (11 / 5) (13 / 5) (8627 / 10000) (383 / 500) p
  else reciprocalCurveAffine (13 / 5) (13 / 4) (383 / 500) (321 / 500) p

end HlawkaSchatten.AboveExponent
