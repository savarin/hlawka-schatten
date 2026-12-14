/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairRepairScalar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The full high-L scalar coefficient in the critical-point repair

The actual logarithmic derivative proves monotonicity in L. The already
checked .61 reserve supplies the original strict coefficient 122/85.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

private noncomputable def highLog (β x : ℝ) : ℝ :=
  β * Real.log x - (β + 1) * Real.log (1 + x)

private theorem highLog_hasDerivAt {β x : ℝ} (hx : 0 < x) :
    HasDerivAt (highLog β) ((β - x) / (x * (1 + x))) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hh := (((hasDerivAt_id x).log hx.ne').const_mul β).sub
    ((((hasDerivAt_id x).const_add 1).log hx1.ne').const_mul (β + 1))
  convert! hh using 1 <;> simp [highLog]
  all_goals field_simp [hx.ne', hx1.ne'] <;> ring

private theorem exp_highLog {β x : ℝ} (hx : 0 < x) :
    Real.exp (highLog β x) = (x / (1 + x)) ^ (β + 1) / x := by
  have hx1 : 0 < 1 + x := by linarith
  have he : Real.exp (highLog β x) = x ^ β / (1 + x) ^ (β + 1) := by
    dsimp only [highLog]
    rw [Real.exp_sub, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx1]
    congr 1 <;> congr 1 <;> ring
  rw [he, Real.div_rpow hx.le hx1.le, Real.rpow_add_one hx.ne']
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx1 (β + 1)).ne']

private theorem highLog_mono {β a b : ℝ} (ha : 0 < a) (hb : b ≤ β) :
    MonotoneOn (highLog β) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x : ℝ => (β - x) / (x * (1 + x))) (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    exact (highLog_hasDerivAt (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    exact (highLog_hasDerivAt (lt_of_lt_of_le ha (interior_subset hx).1)).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Icc a b := interior_subset hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx'.1
    exact div_nonneg (sub_nonneg.mpr (hx'.2.trans hb)) (by positivity)

/-- The original high-L coefficient exceeds 122/85 on its entire closed parameter range. -/
theorem largePair_highL_scalar {β L η : ℝ}
    (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4)
    (hη : 0 < η) (hηU : η ≤ 17 / 10)
    (hL : 4 * β / 9 ≤ L) (hLU : L ≤ 11 * β / 20) :
    (122 / 85 : ℝ) <
      (β + 4 + 2 * L) * (β + 1) * (L / (1 + L)) ^ (β + 1) / (η * L) := by
  let l : ℝ := 4 * β / 9
  have hβ0 : 0 < β := by linarith only [hβ]
  have hl : 0 < l := by dsimp only [l]; positivity
  have hlL : l ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le hl hlL
  have hLb : L ≤ β := by nlinarith only [hLU, hβ0]
  have hmono := highLog_mono (β := β) hl hLb
  have hg : (l / (1 + l)) ^ (β + 1) / l ≤ (L / (1 + L)) ^ (β + 1) / L := by
    have hh := Real.exp_le_exp.mpr (hmono ⟨le_rfl, hlL⟩ ⟨hlL, le_rfl⟩ hlL)
    simpa only [exp_highLog hl, exp_highLog hL0] using hh
  have hc : (β + 4 + 2 * l) * (β + 1) / η ≤ (β + 4 + 2 * L) * (β + 1) / η := by
    apply (div_le_div_iff_of_pos_right hη).2
    exact mul_le_mul_of_nonneg_right (by linarith only [hlL]) (by linarith only [hβ0])
  have hprod := mul_le_mul hc hg
    (div_nonneg (Real.rpow_nonneg (by positivity) _) hl.le)
    (div_nonneg (by positivity) hη.le)
  have hq : 0 < β / (β + 9 / 4) := div_pos hβ0 (by linarith)
  have heq : l / (1 + l) = β / (β + 9 / 4) := by
    dsimp only [l]
    field_simp
    <;> ring
  have hfirst : 4 * (β + 1) * (β / (β + 9 / 4)) ^ β / η ≤
      ((β + 4 + 2 * l) * (β + 1) / η) * ((l / (1 + l)) ^ (β + 1) / l) := by
    rw [heq, Real.rpow_add_one hq.ne']
    apply (div_le_iff₀ hη).2
    have hh : 4 * (1 + l) ≤ β + 4 + 2 * l := by dsimp only [l]; linarith only [hβ0]
    have hm := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (by linarith only [hβ0] : 0 ≤ β + 1) (Real.rpow_nonneg hq.le β))
    have hident : β / (β + 9 / 4) = l / (1 + l) := heq.symm
    rw [hident] at hm ⊢
    field_simp [hη.ne', hl.ne', (show 1 + l ≠ 0 by linarith only [hl])]
    nlinarith only [hh, hm]
  have hscalar := largePair_repair_scalar hβ hβU
  have hstrict : (122 / 85 : ℝ) < 4 * (β + 1) * (β / (β + 9 / 4)) ^ β / η := by
    apply (lt_div_iff₀ hη).2
    nlinarith only [hscalar, hηU]
  apply hstrict.trans_le (hfirst.trans ?_)
  convert! hprod using 1 <;> field_simp [hη.ne', hL0.ne'] <;> ring

end HlawkaSchatten.AboveExponent
