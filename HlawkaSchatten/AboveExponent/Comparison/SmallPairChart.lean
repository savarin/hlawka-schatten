/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PairChart

/-! # Actual signed small-pair graph coordinates, including zero off-diagonal norm -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem unit_pair_small_chart {p Q : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q < 1)
    (v : Fin 3 → ℝ) (hv : powerSum p v = 1) (hb : 0 < v 0) (hTQ : pairOffNorm p v ≤ Q) :
    let b0 := largePairB p Q
    let x : Fin 2 → ℝ := ![v 1/v 0, v 2/v 0]
    0 < b0 ∧ b0 ≤ v 0 ∧ (∀ j, |x j| ≤ Q/b0) ∧ 1+powerSum p x ≤ b0^(-p) := by
  let b0 := largePairB p Q
  let x : Fin 2 → ℝ := ![v 1/v 0, v 2/v 0]
  have hb0 : 0 < b0 := largePairB_pos hp hQ hQ1
  have ht := pairOffNorm_rpow hp v
  have hd := unit_pair_chart_data hp v hv hb
  have hsum : (v 0)^p+|v 1|^p+|v 2|^p = 1 := by
    simpa only [powerSum, Fin.sum_univ_three, abs_of_pos hb] using hv
  have hbp : b0^p = 1-Q^p := largePairB_rpow hp hQ hQ1
  have hTpow := Real.rpow_le_rpow ht.1 hTQ hp.le
  have hble : b0 ≤ v 0 := by
    apply (Real.rpow_le_rpow_iff hb0.le hb.le hp).mp
    rw [hbp]
    linarith only [hTpow, ht.2, hsum]
  have hdiv : pairOffNorm p v/v 0 ≤ Q/b0 := by
    apply le_trans (div_le_div_of_nonneg_right hTQ hb.le)
    have hh := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hb0 hble) hQ.le
    simpa only [div_eq_mul_inv, one_mul] using hh
  have h1 : |v 1/v 0| ≤ Q/b0 := by
    rw [abs_div, abs_of_pos hb]
    exact (div_le_div_of_nonneg_right hd.2.2.1 hb.le).trans hdiv
  have h2 : |v 2/v 0| ≤ Q/b0 := by
    rw [abs_div, abs_of_pos hb]
    exact (div_le_div_of_nonneg_right hd.2.2.2 hb.le).trans hdiv
  have hgraph : 1+powerSum p x = (v 0)^(-p) := by
    have hxy : powerSum p x = (|v 1|^p+|v 2|^p)/(v 0)^p := by
      change (∑ j : Fin 2, |x j|^p) = _
      rw [Fin.sum_univ_two]
      change |v 1/v 0|^p+|v 2/v 0|^p = _
      rw [abs_div, abs_div, abs_of_pos hb,
        Real.div_rpow (abs_nonneg _) hb.le, Real.div_rpow (abs_nonneg _) hb.le, ← add_div]
    rw [hxy, Real.rpow_neg hb.le]
    field_simp [(Real.rpow_pos_of_pos hb p).ne']
    nlinarith only [hsum]
  refine ⟨hb0, hble, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact h1
    · exact h2
  · rw [hgraph]
    exact Real.rpow_le_rpow_of_nonpos hb0 hble (by linarith only [hp])

end HlawkaSchatten.AboveExponent
