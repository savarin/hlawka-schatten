/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.CyclicBridge
public import HlawkaSchatten.AboveExponent.Foundation.Threshold
public import HlawkaSchatten.AboveExponent.Reduction.DimensionAdapter
public import HlawkaSchatten.AboveExponent.Reduction.NormalizedEnvelope

/-!
# The infimum of the reciprocal gap quotient

Only triples with positive triple gap enter the infimum. Its basic
bounds and cost inequality do not require an attaining triple.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The reciprocal quotient, used only with a positive triple gap. -/
noncomputable def gapQuotient (p : ℝ) (x y z : Fin 3 → ℝ) : ℝ :=
  pairGapSum (lpNorm p) x y z / tripleGap (lpNorm p) x y z

/-- All real three-coordinate triples with a positive denominator contribute. -/
def reciprocalValues (p : ℝ) : Set ℝ :=
  {v | ∃ x y z : Fin 3 → ℝ, 0 < tripleGap (lpNorm p) x y z ∧ gapQuotient p x y z = v}

/-- The sharp reciprocal is an infimum over the complete set, not a selected class. -/
noncomputable def sharpReciprocal (p : ℝ) : ℝ := sInf (reciprocalValues p)

/-- The zero-total cyclic trial has positive equal gaps and quotient one. -/
theorem reciprocalValues_nonempty {p : ℝ} (hp : 1 < p) : (reciprocalValues p).Nonempty := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by norm_num [cyclicB, cyclicA, add_comm]
  have ht : tripleGap (lpNorm p) (cyclicX 2) (cyclicY 2) (cyclicZ 2) = 3 * cyclicA p 2 := by
    rw [cyclic_tripleGap hp0 (by norm_num)]
    norm_num
  have hd : pairGapSum (lpNorm p) (cyclicX 2) (cyclicY 2) (cyclicZ 2) = 3 * cyclicA p 2 := by
    rw [cyclic_pairGapSum (by norm_num), hB]
    ring
  refine ⟨1, cyclicX 2, cyclicY 2, cyclicZ 2, ?_, ?_⟩
  · rw [ht]
    positivity
  · rw [gapQuotient, hd, ht, div_self (by positivity)]

/-- The rough exponent bound bounds every member of the quotient set below. -/
theorem reciprocalValues_bddBelow {p : ℝ} (hp : 1 < p) : BddBelow (reciprocalValues p) := by
  refine ⟨1 / p, ?_⟩
  rintro v ⟨x, y, z, hD, rfl⟩
  exact reciprocalGap_lower_bound hp x y z hD

/-- The infimum remains strictly separated from zero at every finite exponent. -/
theorem one_div_le_sharpReciprocal {p : ℝ} (hp : 1 < p) : 1 / p ≤ sharpReciprocal p := by
  apply le_csInf (reciprocalValues_nonempty hp)
  rintro v ⟨x, y, z, hD, rfl⟩
  exact reciprocalGap_lower_bound hp x y z hD

/-- Every actual positive-gap triple bounds the infimum from above. -/
theorem sharpReciprocal_le_gapQuotient {p : ℝ} (hp : 1 < p) (x y z : Fin 3 → ℝ)
    (hD : 0 < tripleGap (lpNorm p) x y z) : sharpReciprocal p ≤ gapQuotient p x y z := by
  exact csInf_le (reciprocalValues_bddBelow hp) ⟨x, y, z, hD, rfl⟩

/-- An attained cyclic ratio supplies a trial, without selecting a maximizing branch. -/
theorem sharpReciprocal_le_reciprocalCyclic {p : ℝ} (hp : 1 < p) :
    sharpReciprocal p ≤ 1 / cyclicConstant p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK : 0 < cyclicConstant p := zero_lt_one.trans_le (one_le_cyclicConstant hp)
  obtain ⟨t, ht, hR⟩ := cyclic_maximum_attained hp
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hden := cyclic_denominator_pos hp ht0
  have hd : 0 < pairGapSum (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) := by
    rw [cyclic_pairGapSum ht0]
    exact hden
  have he : tripleGap (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) =
      cyclicConstant p * pairGapSum (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) := by
    rw [cyclic_tripleGap hp0 ht0, cyclic_pairGapSum ht0]
    exact (div_eq_iff hden.ne').mp hR
  have htpos : 0 < tripleGap (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) := by
    rw [he]
    exact mul_pos hK hd
  have hq : gapQuotient p (cyclicX t) (cyclicY t) (cyclicZ t) = 1 / cyclicConstant p := by
    unfold gapQuotient
    apply (div_eq_div_iff htpos.ne' hK.ne').mpr
    nlinarith only [he]
  rw [← hq]
  exact sharpReciprocal_le_gapQuotient hp _ _ _ htpos

/-- The reciprocal lies strictly between zero and one above the critical exponent. -/
theorem sharpReciprocal_pos_and_lt_one {p : ℝ} (hp : criticalExponent < p) :
    0 < sharpReciprocal p ∧ sharpReciprocal p < 1 := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hK := one_lt_cyclicConstant_above hp
  refine ⟨(one_div_pos.mpr (zero_lt_one.trans hp1)).trans_le
    (one_div_le_sharpReciprocal hp1), ?_⟩
  apply (sharpReciprocal_le_reciprocalCyclic hp1).trans_lt
  exact (div_lt_iff₀ (zero_lt_one.trans hK)).mpr (by simpa only [one_mul] using hK)

/-- The defining infimum gives the cost inequality for every three-coordinate triple. -/
theorem sharpReciprocal_cost_fin_three {p : ℝ} (hp : 1 < p) (x y z : Fin 3 → ℝ) :
    pairSizeSum (lpNorm p) x y z ≤ (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) x y z +
      sharpReciprocal p * lpNorm p (x + y + z) := by
  have hT : lpNorm p (x + y + z) ≤ lpNorm p x + lpNorm p y + lpNorm p z :=
    (lpNorm_add hp.le (x + y) z).trans
      (add_le_add (lpNorm_add hp.le x y) (le_refl (lpNorm p z)))
  have hD : 0 ≤ tripleGap (lpNorm p) x y z := by unfold tripleGap; linarith
  have hb : sharpReciprocal p * tripleGap (lpNorm p) x y z ≤ pairGapSum (lpNorm p) x y z := by
    rcases lt_or_eq_of_le hD with hd | hd
    · exact (le_div_iff₀ hd).mp (sharpReciprocal_le_gapQuotient hp x y z hd)
    · rw [← hd, mul_zero]
      exact pairGapSum_nonneg hp.le x y z
  rw [tripleGap_eq_cost, pairGapSum_eq_cost] at hb
  nlinarith only [hb]

/-- The cost bound is lifted before any extra-coordinate variation is used. -/
theorem sharpReciprocal_cost_all {p : ℝ} (hp : criticalExponent < p)
    {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    pairSizeSum (lpNorm p) x y z ≤ (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) x y z +
      sharpReciprocal p * lpNorm p (x + y + z) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hl := sharpReciprocal_pos_and_lt_one hp
  exact cost_bound_of_fin_three hp1 hl.1 hl.2 (sharpReciprocal_cost_fin_three hp1) x y z

/-- The endpoint value explicitly inherits the registered constant-one theorem. -/
theorem sharpReciprocal_criticalExponent : sharpReciprocal criticalExponent = 1 := by
  have hp1 : 1 < criticalExponent := by linarith [two_lt_criticalExponent]
  apply le_antisymm
  · calc
      sharpReciprocal criticalExponent ≤ 1 / cyclicConstant criticalExponent :=
        sharpReciprocal_le_reciprocalCyclic hp1
      _ = 1 := by rw [cyclicConstant_criticalExponent]; norm_num
  · apply le_csInf (reciprocalValues_nonempty hp1)
    rintro v ⟨x, y, z, hD, rfl⟩
    unfold gapQuotient
    apply (le_div_iff₀ hD).mpr
    simpa only [one_mul] using hlawka_at_criticalExponent 3 x y z

end HlawkaSchatten.AboveExponent
