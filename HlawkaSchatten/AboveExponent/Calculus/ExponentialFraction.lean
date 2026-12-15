/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! # A decreasing exponential quotient

Two elementary exponential tangents control the quotient without a
logarithmic-derivative oracle. Applications supply actual derivatives.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus

theorem exponential_fraction_slope_neg {p u z du dz : ℝ}
    (hp : 0 < p) (hu : 0 < u) (hz : 0 < z) (hsmall : 2 * z + u < 1)
    (hdu : p * du = -u) (hdz : p * dz ≤ -2 * z) :
    ((Real.exp (-z) * dz) * (Real.exp u - 1) -
      (1 - Real.exp (-z)) * (Real.exp u * du)) / (Real.exp u - 1) ^ 2 < 0 := by
  let a := Real.exp (-z)
  let d := Real.exp u - 1
  let n := 1 - Real.exp (-z)
  have ha : 0 < a := Real.exp_pos _
  have hd : 0 < d := by
    dsimp only [d]
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hu
  have hn : 0 < n := by
    dsimp only [n]
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr
      (show -z < 0 by linarith only [hz])
  have htanZ : 1 - z ≤ a := by
    simpa only [a, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-z)
  have hzn : n ≤ z := by change 1 - a ≤ z; linarith only [htanZ]
  have hgap : 0 < 2 * a - 1 - u := by linarith only [htanZ, hsmall]
  have htanU : u * Real.exp u ≤ (1 + u) * d := by
    have h := Real.add_one_le_exp u
    dsimp only [d]
    nlinarith only [h]
  have h1 := mul_le_mul_of_nonneg_right hdz (mul_nonneg ha.le hd.le)
  have h2 := mul_le_mul_of_nonneg_left htanU hn.le
  have h3 := mul_le_mul_of_nonneg_right hzn
    (show 0 ≤ 2 * a * d by positivity)
  have hstrict : 0 < n * d * (2 * a - 1 - u) := mul_pos (mul_pos hn hd) hgap
  have he : p * ((a * dz) * d - n * (Real.exp u * du)) =
      a * (p * dz) * d + n * Real.exp u * u := by
    calc
      _ = a * (p * dz) * d - n * Real.exp u * (p * du) := by ring
      _ = _ := by rw [hdu]; ring
  have hpn : p * ((a * dz) * d - n * (Real.exp u * du)) < 0 := by
    nlinarith only [h1, h2, h3, hstrict, he]
  have hnum : (a * dz) * d - n * (Real.exp u * du) < 0 := by
    by_contra h
    have hh := mul_nonneg hp.le (le_of_not_gt h)
    linarith only [hpn, hh]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero hd.ne')

theorem exponential_fraction_hasDerivAt {U Z : ℝ → ℝ} {du dz p : ℝ}
    (hU : HasDerivAt U du p) (hZ : HasDerivAt Z dz p) (hu : 0 < U p) :
    HasDerivAt (fun x => (1 - Real.exp (-Z x)) / (Real.exp (U x) - 1))
      (((Real.exp (-Z p) * dz) * (Real.exp (U p) - 1) -
        (1 - Real.exp (-Z p)) * (Real.exp (U p) * du)) / (Real.exp (U p) - 1) ^ 2) p := by
  have hd : Real.exp (U p) - 1 ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hu
  have hn := (hasDerivAt_const p (1 : ℝ)).sub hZ.neg.exp
  have hden := hU.exp.sub (hasDerivAt_const p (1 : ℝ))
  convert! hn.div hden hd using 1 <;>
    dsimp only [Pi.sub_apply, Pi.neg_apply] <;> field_simp [hd] <;> ring

end HlawkaSchatten.AboveExponent.Calculus
