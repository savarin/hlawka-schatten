/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.TwoKnotAngularInterpolation

/-! # Original three-column common angular offset payment -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original summed actual budget gives the exact COMMON-multiplier residual. -/
theorem common_angular_offset_identity {ell L M y z : ℝ}
    (hbudget : ell*y+(2-ell)*z=6) :
    6*M-M*(L*y+(2-L)*z)=M*(L-ell)*(z-y) := by
  have h := congrArg (fun u : ℝ => M*u) hbudget
  nlinarith only [h]

/-- The same actual budget and angular reserve pay the whole original two-knot common offset. -/
theorem common_angular_offset_two_knot_nonneg {a b ell L0 L1 M0 M1 y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (horder : 0 ≤ (M0-M1)*(L0-L1))
    (hell : ell ≤ a*L0+b*L1) (hbudget : ell*y+(2-ell)*z=6) (hR : y ≤ z) :
    0 ≤ a*(6*M0-M0*(L0*y+(2-L0)*z))+b*(6*M1-M1*(L1*y+(2-L1)*z)) := by
  rw [common_angular_offset_identity hbudget,common_angular_offset_identity hbudget]
  have h := two_knot_common_angular_nonneg ha hb hab hM0 hM1 horder hell
  have hp := mul_nonneg h (sub_nonneg.mpr hR)
  convert hp using 1 <;> ring

end HlawkaSchatten.AboveExponent
