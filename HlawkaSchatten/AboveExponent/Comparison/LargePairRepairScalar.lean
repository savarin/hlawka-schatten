/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairLogConvexity
public import HlawkaSchatten.AboveExponent.Comparison.LargePairScalarConstants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The uniform .61 scalar reserve in the critical-point repair

The logarithmic tangent at beta=1 controls the whole original closed
range. No sampled exponent or independent convexity premise is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

private noncomputable def repairLog (x : ℝ) : ℝ :=
  Real.log (x + 1) + x * (Real.log x - Real.log (x + 9 / 4))

private theorem repairLog_derivative_at_one :
    HasDerivAt repairLog (1 / 2 + 9 / 13 - Real.log (13 / 4 : ℝ)) 1 := by
  have h1 := ((hasDerivAt_id (1 : ℝ)).add_const 1).log (by norm_num)
  have h2 := (hasDerivAt_id (1 : ℝ)).mul
    (((hasDerivAt_id (1 : ℝ)).log (by norm_num)).sub
      (((hasDerivAt_id (1 : ℝ)).add_const (9 / 4 : ℝ)).log (by norm_num)))
  convert! h1.add h2 using 1 <;> norm_num [repairLog] <;> ring

private theorem repairLog_tangent {x : ℝ} (hx : x ∈ Icc (7 / 10 : ℝ) (9 / 4)) :
    repairLog 1 + (x - 1) * (1 / 2 + 9 / 13 - Real.log (13 / 4 : ℝ)) ≤ repairLog x := by
  have hc : ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) repairLog := largePair_repair_log_convex
  have h1 : (1 : ℝ) ∈ Icc (7 / 10 : ℝ) (9 / 4) := by norm_num
  rcases lt_trichotomy x 1 with h | h | h
  · have hs := hc.slope_le_of_hasDerivAt hx h1 h repairLog_derivative_at_one
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).1 hs
    nlinarith only [hm]
  · subst x
    simp
  · have hs := hc.le_slope_of_hasDerivAt h1 hx h repairLog_derivative_at_one
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).1 hs
    nlinarith only [hm]

private theorem exp_repairLog {x : ℝ} (hx : 0 < x) :
    Real.exp (repairLog x) = (1 + x) * (x / (x + 9 / 4)) ^ x := by
  have hc : 0 < x + (9 / 4 : ℝ) := by linarith
  have ha : 0 < x + 1 := by linarith
  rw [Real.rpow_def_of_pos (div_pos hx hc), Real.log_div hx.ne' hc.ne']
  dsimp only [repairLog]
  rw [Real.exp_add, Real.exp_log ha]
  congr 1 <;> ring

/-- The original repair coefficient exceeds .61 throughout its full closed beta range. -/
theorem largePair_repair_scalar {β : ℝ} (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4) :
    (61 / 100 : ℝ) < (1 + β) * (β / (β + 9 / 4)) ^ β := by
  let slope : ℝ := 1 / 2 + 9 / 13 - Real.log (13 / 4 : ℝ)
  have hs0 : 0 ≤ slope := by
    dsimp only [slope]
    linarith only [largePair_log_thirteen_quarters_bounds.2]
  have hsU : slope ≤ (1 / 50 : ℝ) := by
    dsimp only [slope]
    linarith only [largePair_log_thirteen_quarters_bounds.1]
  have ht := repairLog_tangent ⟨hβ, hβU⟩
  have hm := mul_nonneg (sub_nonneg.mpr hβ) hs0
  have hlog : repairLog 1 - 3 / 500 ≤ repairLog β := by
    change repairLog 1 + (β - 1) * slope ≤ repairLog β at ht
    nlinarith only [ht, hm, hsU]
  have hbase : Real.exp (repairLog 1) = (8 / 13 : ℝ) := by
    rw [exp_repairLog (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have he : (8 / 13 : ℝ) * Real.exp (-(3 / 500 : ℝ)) ≤ Real.exp (repairLog β) := by
    have hh := Real.exp_le_exp.mpr hlog
    rw [show repairLog 1 - 3 / 500 = repairLog 1 + (-(3 / 500 : ℝ)) by ring,
      Real.exp_add, hbase] at hh
    exact hh
  have htaylor : 1 - (3 / 500 : ℝ) ≤ Real.exp (-(3 / 500 : ℝ)) := by
    have hh := Real.add_one_le_exp (-(3 / 500 : ℝ))
    linarith only [hh]
  calc
    (61 / 100 : ℝ) < (8 / 13 : ℝ) * (1 - 3 / 500) := by norm_num
    _ ≤ (8 / 13 : ℝ) * Real.exp (-(3 / 500 : ℝ)) :=
      mul_le_mul_of_nonneg_left htaylor (by norm_num)
    _ ≤ Real.exp (repairLog β) := he
    _ = _ := exp_repairLog (by linarith only [hβ])

end HlawkaSchatten.AboveExponent
