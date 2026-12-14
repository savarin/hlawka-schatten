/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairVectors

/-! # Actual signed unit complementary-pair coordinates -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

noncomputable def pairOffNorm (p : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (|v 1|^p+|v 2|^p)^(1/p)

theorem pairOffNorm_rpow {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ) :
    0 ≤ pairOffNorm p v ∧ (pairOffNorm p v)^p = |v 1|^p+|v 2|^p := by
  have hS : 0 ≤ |v 1|^p+|v 2|^p := by positivity
  refine ⟨Real.rpow_nonneg hS _, ?_⟩
  simpa only [pairOffNorm, one_div, inv_inv] using
    Real.rpow_rpow_inv hS (inv_ne_zero hp.ne')

theorem unit_pair_chart_data {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : powerSum p v = 1) (hb : 0 < v 0) :
    pairOffNorm p v < 1 ∧ v 0 = largePairB p (pairOffNorm p v) ∧
      |v 1| ≤ pairOffNorm p v ∧ |v 2| ≤ pairOffNorm p v := by
  have hT := pairOffNorm_rpow hp v
  have hsum : (v 0)^p+|v 1|^p+|v 2|^p = 1 := by
    simpa only [powerSum, Fin.sum_univ_three, abs_of_pos hb] using hv
  have hpow : (v 0)^p = 1-(pairOffNorm p v)^p := by linarith only [hT.2, hsum]
  have hT1 : pairOffNorm p v < 1 := by
    apply (Real.rpow_lt_rpow_iff hT.1 zero_le_one hp).mp
    rw [Real.one_rpow]
    linarith only [hpow, Real.rpow_pos_of_pos hb p]
  have hbformula : v 0 = largePairB p (pairOffNorm p v) := by
    unfold largePairB
    rw [← hpow]
    simpa only [one_div] using (Real.rpow_rpow_inv hb.le hp.ne').symm
  have h1 : |v 1| ≤ pairOffNorm p v := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) hT.1 hp).mp
    linarith only [hT.2, Real.rpow_nonneg (abs_nonneg (v 2)) p]
  have h2 : |v 2| ≤ pairOffNorm p v := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) hT.1 hp).mp
    linarith only [hT.2, Real.rpow_nonneg (abs_nonneg (v 1)) p]
  exact ⟨hT1, hbformula, h1, h2⟩

theorem unit_pair_large_chart {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : powerSum p v = 1) (hb : 0 < v 0) (hT : 0 < pairOffNorm p v) :
    |v 1/pairOffNorm p v|^p+|v 2/pairOffNorm p v|^p = 1 ∧
      v = largePairVector p (pairOffNorm p v) (v 1/pairOffNorm p v) (v 2/pairOffNorm p v) := by
  have ht := pairOffNorm_rpow hp v
  have hd := unit_pair_chart_data hp v hv hb
  have hunit : |v 1/pairOffNorm p v|^p+|v 2/pairOffNorm p v|^p = 1 := by
    rw [abs_div, abs_div, abs_of_pos hT,
      Real.div_rpow (abs_nonneg _) hT.le, Real.div_rpow (abs_nonneg _) hT.le, ← add_div, ← ht.2]
    exact div_self (Real.rpow_pos_of_pos hT p).ne'
  refine ⟨hunit, ?_⟩
  ext m
  fin_cases m
  · exact hd.2.1
  · change v 1 = pairOffNorm p v*(v 1/pairOffNorm p v)
    field_simp [hT.ne']
  · change v 2 = pairOffNorm p v*(v 2/pairOffNorm p v)
    field_simp [hT.ne']

end HlawkaSchatten.AboveExponent
