/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

/-! A uniform quadratic majorant for the short-row positive power, without a sampled exponent. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem shortPower_second_bound {y x : ℝ}
    (hy1 : 1 ≤ y) (hy5 : y ≤ 5 / 4) (hx : 118 / 159 ≤ x) :
    y * (y - 1) * x ^ (y - 2) ≤ 1 / 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 118 / 159) hx
  have hfac : y * (y - 1) ≤ 5 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy5) (show 0 ≤ y + 1 / 4 by linarith)]
  have hpow : x ^ (y - 2) ≤ 159 / 118 := by
    by_cases hx1 : x ≤ 1
    · calc
        x ^ (y - 2) ≤ x ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
        _ = 1 / x := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 159 / 118 := (div_le_iff₀ hx0).mpr (by nlinarith only [hx])
    · have h := Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge hx1).le
        (show y - 2 ≤ 0 by linarith)
      rw [Real.rpow_zero] at h
      exact h.trans (by norm_num)
  have hb := mul_le_mul hfac hpow (Real.rpow_nonneg hx0.le _) (by norm_num : (0 : ℝ) ≤ 5 / 16)
  norm_num at hb
  linarith only [hb]

/-- The right side integrates using only the first two centered moments. -/
theorem shortPower_quadratic_upper {y x : ℝ}
    (hy0 : 0 ≤ y) (hy5 : y ≤ 5 / 4) (hx : 118 / 159 ≤ x) :
    x ^ y ≤ 1 + y * (x - 1) + (1 / 4 : ℝ) * (x - 1) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 118 / 159) hx
  by_cases hy1 : y ≤ 1
  · have h := rpow_one_add_le_one_add_mul_self
      (s := x - 1) (by linarith) hy0 hy1
    rw [show 1 + (x - 1) = x by ring] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have hy1' : 1 ≤ y := (lt_of_not_ge hy1).le
  let g : ℝ → ℝ := fun u => 1 + y * (u - 1) + (1 / 4 : ℝ) * (u - 1) ^ 2 - u ^ y
  let dg : ℝ → ℝ := fun u => y + (1 / 2 : ℝ) * (u - 1) - y * u ^ (y - 1)
  let ddg : ℝ → ℝ := fun u => 1 / 2 - y * (y - 1) * u ^ (y - 2)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt g (dg u) u := by
    have hs := (hasDerivAt_id u).sub_const 1
    have hp := (hasDerivAt_id u).rpow_const (p := y) (Or.inl hu.ne')
    have h := (((hasDerivAt_const u (1 : ℝ)).add (hs.const_mul y)).add
      ((hs.pow 2).const_mul (1 / 4 : ℝ))).sub hp
    convert! h using 1 <;> simp only [g, dg, id_eq] <;> ring
  have hdd (u : ℝ) (hu : 0 < u) : HasDerivAt dg (ddg u) u := by
    have hs := (hasDerivAt_id u).sub_const 1
    have hp := ((hasDerivAt_id u).rpow_const (p := y - 1) (Or.inl hu.ne')).const_mul y
    have h := ((hasDerivAt_const u y).add (hs.const_mul (1 / 2 : ℝ))).sub hp
    convert! h using 1 <;> simp only [dg, ddg, id_eq,
      show y - 1 - 1 = y - 2 by ring] <;> ring
  have hpos (u : ℝ) (hu : u ∈ Ici (118 / 159 : ℝ)) : 0 < u :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 118 / 159) hu
  have hconv : ConvexOn ℝ (Ici (118 / 159 : ℝ)) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (118 / 159 : ℝ))
      (fun u hu => (hd u (hpos u hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hpos u (interior_subset hu))).hasDerivWithinAt)
      (fun u hu => (hdd u (hpos u (interior_subset hu))).hasDerivWithinAt)
    intro u hu
    exact sub_nonneg.mpr (shortPower_second_bound hy1' hy5 (interior_subset hu))
  have hg1 : g 1 = 0 := by simp [g]
  have hd1 : HasDerivAt g 0 1 := by simpa [dg] using hd 1 (by norm_num)
  have hm : 0 ≤ g x := by
    rcases lt_trichotomy x 1 with hlt | heq | hgt
    · have hs := hconv.slope_le_of_hasDerivAt hx (by norm_num : (1 : ℝ) ∈ Ici (118 / 159)) hlt hd1
      rw [slope_def_field, hg1] at hs
      have hn := (div_le_iff₀ (sub_pos.mpr hlt)).mp hs
      linarith only [hn]
    · simp [heq, hg1]
    · have hs := hconv.le_slope_of_hasDerivAt (by norm_num : (1 : ℝ) ∈ Ici (118 / 159)) hx hgt hd1
      rw [slope_def_field, hg1] at hs
      have hn := (le_div_iff₀ (sub_pos.mpr hgt)).mp hs
      linarith only [hn]
  dsimp only [g] at hm
  linarith only [hm]

end HlawkaSchatten.AboveExponent.Uniform
