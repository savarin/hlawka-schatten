/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Original logarithmic tangent-loss bound

This is the original mean-loss estimate used by the DDD floor and peak
interpolation, with its exact denominator and no numerical retuning.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def logTangentReserve (m W x : ℝ) : ℝ :=
  (x - W) ^ 2 / (2 * m) - x + W + W * (Real.log x - Real.log W)

/-- The original tangent reserve has its exact signed derivative on the positive ray. -/
theorem logTangentReserve_hasDerivAt {m W x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (logTangentReserve m W) ((x - W) * (x - m) / (m * x)) x := by
  have h := ((((((hasDerivAt_id x).sub_const W).pow 2).div_const (2 * m)).sub
    (hasDerivAt_id x)).add_const W).add
      (((Real.hasDerivAt_log hx.ne').sub_const (Real.log W)).const_mul W)
  convert! h using 1 <;> dsimp [logTangentReserve] <;>
    field_simp [hm.ne', hx.ne'] <;> ring

/-- The original logarithmic tangent defect is bounded by the SAME quadratic reserve. -/
theorem log_tangent_quadratic_upper {m W r : ℝ} (hm : 0 < m) (hW : m ≤ W) (hr : m ≤ r) :
    r - W - W * (Real.log r - Real.log W) ≤ (r - W) ^ 2 / (2 * m) := by
  have hd (x : ℝ) (hx : m ≤ x) := logTangentReserve_hasDerivAt (W := W) hm (hm.trans_le hx)
  have hz : logTangentReserve m W W = 0 := by simp [logTangentReserve]
  have hmin : 0 ≤ logTangentReserve m W r := by
    by_cases hWr : W ≤ r
    · have hmono : MonotoneOn (logTangentReserve m W) (Set.Ici W) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici W)
        · intro x hx
          exact (hd x (hW.trans hx)).continuousAt.continuousWithinAt
        · intro x hx
          exact (hd x (hW.trans (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxW : W ≤ x := interior_subset hx
          have hxm : m ≤ x := hW.trans hxW
          rw [(hd x hxm).deriv]
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxW) (sub_nonneg.mpr hxm))
            (mul_nonneg hm.le (hm.trans_le hxm).le)
      have h := hmono (show W ∈ Set.Ici W from le_rfl)
        (show r ∈ Set.Ici W from hWr) hWr
      rwa [hz] at h
    · have hrW : r ≤ W := (lt_of_not_ge hWr).le
      have hanti : AntitoneOn (logTangentReserve m W) (Set.Icc m W) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc m W)
        · intro x hx
          exact (hd x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          exact (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxm : m ≤ x := (interior_subset hx).1
          have hxW : x ≤ W := (interior_subset hx).2
          rw [(hd x hxm).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxW) (sub_nonneg.mpr hxm))
            (mul_nonneg hm.le (hm.trans_le hxm).le)
      have h := hanti (show r ∈ Set.Icc m W from ⟨hr, hrW⟩)
        (show W ∈ Set.Icc m W from ⟨hW, le_rfl⟩) hrW
      rwa [hz] at h
  dsimp only [logTangentReserve] at hmin
  linarith only [hmin]

end HlawkaSchatten.AboveExponent
