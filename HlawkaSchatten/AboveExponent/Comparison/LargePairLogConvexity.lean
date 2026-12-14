/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The two logarithmic convexity estimates in the endpoint proof

These are the actual scalar functions on the original closed beta range.
All first and second differentiations and their signs are internal.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

private noncomputable def baseLog (a c x : ℝ) : ℝ :=
  Real.log (x + a) + x * (Real.log x - Real.log (x + c))

private noncomputable def baseSlope (a c x : ℝ) : ℝ :=
  1 / (x + a) + Real.log x - Real.log (x + c) + c / (x + c)

private noncomputable def baseSecond (a c x : ℝ) : ℝ :=
  -1 / (x + a) ^ 2 + c ^ 2 / (x * (x + c) ^ 2)

private theorem baseLog_hasDerivAt {a c x : ℝ}
    (hx : 0 < x) (ha : 0 < x + a) (hc : 0 < x + c) :
    HasDerivAt (baseLog a c) (baseSlope a c x) x := by
  have h1 := ((hasDerivAt_id x).add_const a).log ha.ne'
  have h2 := (hasDerivAt_id x).mul
    (((hasDerivAt_id x).log hx.ne').sub (((hasDerivAt_id x).add_const c).log hc.ne'))
  convert! h1.add h2 using 1 <;> simp [baseLog, baseSlope]
  all_goals field_simp [hx.ne', ha.ne', hc.ne'] <;> ring

private theorem baseSlope_hasDerivAt {a c x : ℝ}
    (hx : 0 < x) (ha : 0 < x + a) (hc : 0 < x + c) :
    HasDerivAt (baseSlope a c) (baseSecond a c x) x := by
  have h1 := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).add_const a) ha.ne'
  have h2 := (hasDerivAt_id x).log hx.ne'
  have h3 := ((hasDerivAt_id x).add_const c).log hc.ne'
  have h4 := (hasDerivAt_const x c).div ((hasDerivAt_id x).add_const c) hc.ne'
  convert! ((h1.add h2).sub h3).add h4 using 1 <;> simp [baseSlope, baseSecond]
  all_goals field_simp [hx.ne', ha.ne', hc.ne'] <;> ring

private noncomputable def angularLog (x : ℝ) : ℝ :=
  baseLog 2 (20 / 11) x - x / (x + 2) * Real.log 2

private noncomputable def angularSlope (x : ℝ) : ℝ :=
  baseSlope 2 (20 / 11) x - 2 * Real.log 2 / (x + 2) ^ 2

private noncomputable def angularSecond (x : ℝ) : ℝ :=
  baseSecond 2 (20 / 11) x + 4 * Real.log 2 / (x + 2) ^ 3

private theorem angularLog_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt angularLog (angularSlope x) x := by
  have ha : 0 < x + 2 := by linarith
  have hc : 0 < x + (20 / 11 : ℝ) := by linarith
  have h1 := baseLog_hasDerivAt hx ha hc
  have h2 := ((hasDerivAt_id x).div ((hasDerivAt_id x).add_const 2) ha.ne').mul_const (Real.log 2)
  convert! h1.sub h2 using 1 <;> simp [angularLog, angularSlope]
  all_goals field_simp [ha.ne'] <;> ring

private theorem angularSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt angularSlope (angularSecond x) x := by
  have ha : 0 < x + 2 := by linarith
  have hc : 0 < x + (20 / 11 : ℝ) := by linarith
  have h1 := baseSlope_hasDerivAt hx ha hc
  have h2 := (hasDerivAt_const x (2 * Real.log 2)).div
    (((hasDerivAt_id x).add_const 2).pow 2) (pow_ne_zero 2 ha.ne')
  convert! h1.sub h2 using 1 <;> simp [angularSlope, angularSecond]
  all_goals field_simp [ha.ne'] <;> ring

private theorem second_nonneg_of_cross {a c x : ℝ}
    (hx : 0 < x) (ha : 0 < x + a) (hc : 0 < x + c)
    (hcross : x * (x + c) ^ 2 ≤ c ^ 2 * (x + a) ^ 2) :
    0 ≤ baseSecond a c x := by
  have hleft : 0 < (x + a) ^ 2 := sq_pos_of_pos ha
  have hright : 0 < x * (x + c) ^ 2 := mul_pos hx (sq_pos_of_pos hc)
  have hh : 1 / (x + a) ^ 2 ≤ c ^ 2 / (x * (x + c) ^ 2) :=
    (div_le_div_iff₀ hleft hright).2 (by simpa using hcross)
  dsimp only [baseSecond]
  rw [neg_div]
  linarith only [hh]

private theorem repairSecond_nonneg {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :
    0 ≤ baseSecond 1 (9 / 4) x := by
  have hx0 : 0 < x := by linarith only [hx.1]
  apply second_nonneg_of_cross hx0 (by linarith) (by linarith)
  have hdiff : 0 ≤ (9 / 4 - x) * (9 / 4 + x) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (by linarith)
  have hmul := mul_nonneg hx0.le hdiff
  nlinarith only [hmul, sq_nonneg x]

private theorem angularSecond_nonneg {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :
    0 ≤ angularSecond x := by
  have hx0 : 0 < x := by linarith only [hx.1]
  have hcross : x * (x + (20 / 11 : ℝ)) ^ 2 ≤
      (20 / 11 : ℝ) ^ 2 * (x + 2) ^ 2 := by
    have h1 : x ≤ (20 / 11 : ℝ) ^ 2 := by nlinarith only [hx.2]
    have h2 : (x + (20 / 11 : ℝ)) ^ 2 ≤ (x + 2) ^ 2 := by nlinarith only [hx.1]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hb := second_nonneg_of_cross hx0 (by linarith : 0 < x + (2 : ℝ))
    (by linarith : 0 < x + (20 / 11 : ℝ)) hcross
  have hl : 0 ≤ 4 * Real.log 2 / (x + 2) ^ 3 := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (pow_nonneg (by linarith) _)
  dsimp only [angularSecond]
  exact add_nonneg hb hl

/-- The actual repair logarithm is convex on the full closed beta interval. -/
theorem largePair_repair_log_convex :
    ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4))
      (fun x : ℝ => Real.log (x + 1) + x * (Real.log x - Real.log (x + 9 / 4))) := by
  change ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) (baseLog 1 (9 / 4))
  have hd {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :=
    baseLog_hasDerivAt (by linarith only [hx.1] : 0 < x)
      (by linarith only [hx.1] : 0 < x + (1 : ℝ))
      (by linarith only [hx.1] : 0 < x + (9 / 4 : ℝ))
  have hdd {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :=
    baseSlope_hasDerivAt (by linarith only [hx.1] : 0 < x)
      (by linarith only [hx.1] : 0 < x + (1 : ℝ))
      (by linarith only [hx.1] : 0 < x + (9 / 4 : ℝ))
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun x hx => (hd hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hdd (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => repairSecond_nonneg (interior_subset hx))

/-- The original angular logarithm is convex on the full closed beta interval. -/
theorem largePair_angular_log_convex :
    ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4))
      (fun x : ℝ => Real.log (x + 2) + x * (Real.log x - Real.log (x + 20 / 11)) -
        x / (x + 2) * Real.log 2) := by
  change ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) angularLog
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun x hx => (angularLog_hasDerivAt (by linarith only [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => (angularLog_hasDerivAt (by have := (interior_subset hx).1; linarith)).hasDerivWithinAt)
    (fun x hx => (angularSlope_hasDerivAt (by have := (interior_subset hx).1; linarith)).hasDerivWithinAt)
    (fun x hx => angularSecond_nonneg (interior_subset hx))

end HlawkaSchatten.AboveExponent
