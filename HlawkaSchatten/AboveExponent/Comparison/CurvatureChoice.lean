/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection

/-! # Exact lower root choices for projected curvature -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- A lower square-root enclosure gives the original upper quadratic root. -/
theorem curvature_root_choice {H alpha g m L : ℝ}
    (hH : 0 < H) (hg : 0 < g) (hm : 0 < m) (hL : 0 ≤ L)
    (hdisc : L ^ 2 ≤ H ^ 2 - alpha ^ 2 / (m * g ^ 2)) :
    let k := (H + L) / 2
    0 < k ∧ k ≤ H ∧ alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m := by
  have hP : 0 < m * g ^ 2 := by positivity
  have hquot : 0 ≤ alpha ^ 2 / (m * g ^ 2) := div_nonneg (sq_nonneg _) hP.le
  have hLH : L ≤ H := by nlinarith only [hdisc, hquot, hL, hH]
  have hdiv : alpha ^ 2 / (m * g ^ 2) ≤ H ^ 2 - L ^ 2 := by linarith only [hdisc]
  have hbound := (div_le_iff₀ hP).mp hdiv
  dsimp only
  refine ⟨by positivity, by linarith only [hLH], ?_⟩
  convert hbound using 1 <;> ring

/-- Every original one-sided enclosure preserves the quadratic curvature guard. -/
theorem curvature_guard_mono {H0 H alpha0 alpha g0 g m0 m k : ℝ}
    (hk : 0 < k) (hkH : k ≤ H0) (hH : H0 ≤ H)
    (ha : 0 ≤ alpha) (ha0 : alpha ≤ alpha0)
    (hg0 : 0 < g0) (hg : g0 ≤ g) (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hguard : alpha0 ^ 2 ≤ 4 * k * (H0 - k) * g0 ^ 2 * m0) :
    k ≤ H ∧ alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m := by
  have halpha0 : 0 ≤ alpha0 := ha.trans ha0
  have halpha : alpha ^ 2 ≤ alpha0 ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha0) (add_nonneg halpha0 ha)]
  have hg2 : g0 ^ 2 ≤ g ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) (by linarith : 0 ≤ g + g0)]
  have hbase : 0 ≤ 4 * k * (H0 - k) := by positivity
  have hbase' : 0 ≤ 4 * k * (H - k) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (hkH.trans hH)
  have hstep : 4 * k * (H0 - k) ≤ 4 * k * (H - k) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hH k) (by positivity)
  refine ⟨hkH.trans hH, halpha.trans (hguard.trans ?_)⟩
  calc
    _ ≤ 4 * k * (H - k) * g0 ^ 2 * m0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep (sq_nonneg _)) hm0.le
    _ ≤ 4 * k * (H - k) * g ^ 2 * m0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 hbase') hm0.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg hbase' (sq_nonneg _))

end HlawkaSchatten.AboveExponent
