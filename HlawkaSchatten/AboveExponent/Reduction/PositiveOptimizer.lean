/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.Attainment

/-!
# Positive lengths and total-one sharp triples

A quotient below one has no zero input, pair or total vector. Scaling
an actual attaining triple therefore gives total norm one without
adding a geometric or stationary-point hypothesis.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem pairGapSum_eq_tripleGap_of_zero_total {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (ht : x + y + z = 0) :
    pairGapSum (lpNorm p) x y z = tripleGap (lpNorm p) x y z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hxy : x + y = -z := eq_neg_iff_add_eq_zero.mpr ht
  have hxz : x + z = -y := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      x + z + y = x + y + z := by abel
      _ = 0 := ht
  have hyz : y + z = -x := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      y + z + x = x + y + z := by abel
      _ = 0 := ht
  rw [pairGapSum_eq_cost, tripleGap_eq_cost, ht, lpNorm_zero hp0]
  simp only [pairSizeSum, inputSizeSum, hxy, hxz, hyz, lpNorm_neg]
  ring

private theorem tripleGap_le_pairGapSum_of_zero_pair {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (hpair : x + y = 0 ∨ x + z = 0 ∨ y + z = 0) :
    tripleGap (lpNorm p) x y z ≤ pairGapSum (lpNorm p) x y z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hxy := lpNorm_add hp.le x y
  have hxz := lpNorm_add hp.le x z
  have hyz := lpNorm_add hp.le y z
  rw [pairGapSum_eq_cost, tripleGap_eq_cost]
  unfold inputSizeSum pairSizeSum
  rcases hpair with h | h | h
  · have ht : x + y + z = z := by rw [h, zero_add]
    rw [ht, h, lpNorm_zero hp0]
    linarith
  · have ht : x + y + z = y := by
      calc
        x + y + z = (x + z) + y := by abel
        _ = y := by rw [h, zero_add]
    rw [ht, h, lpNorm_zero hp0]
    linarith
  · have ht : x + y + z = x := by
      calc
        x + y + z = x + (y + z) := by abel
        _ = x := by rw [h, add_zero]
    rw [ht, h, lpNorm_zero hp0]
    linarith

/-- A strict quotient below one has all seven actual vector lengths positive. -/
theorem positive_lengths_of_gapQuotient_lt_one {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (hD : 0 < tripleGap (lpNorm p) x y z)
    (hq : gapQuotient p x y z < 1) :
    0 < lpNorm p x ∧ 0 < lpNorm p y ∧ 0 < lpNorm p z ∧
      0 < lpNorm p (x + y) ∧ 0 < lpNorm p (x + z) ∧
      0 < lpNorm p (y + z) ∧ 0 < lpNorm p (x + y + z) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg : pairGapSum (lpNorm p) x y z < tripleGap (lpNorm p) x y z := by
    simpa only [one_mul] using (div_lt_iff₀ hD).mp hq
  have hinput : ¬ (x = 0 ∨ y = 0 ∨ z = 0) := by
    intro hz
    exact (ne_of_lt hg) (pairGapSum_eq_tripleGap_of_zero_input hp x y z hz)
  have hpair : ¬ (x + y = 0 ∨ x + z = 0 ∨ y + z = 0) := by
    intro hz
    exact (not_le_of_gt hg) (tripleGap_le_pairGapSum_of_zero_pair hp x y z hz)
  have htotal : x + y + z ≠ 0 := by
    intro hz
    exact (ne_of_lt hg) (pairGapSum_eq_tripleGap_of_zero_total hp x y z hz)
  exact ⟨lpNorm_pos hp0 (fun h => hinput (Or.inl h)),
    lpNorm_pos hp0 (fun h => hinput (Or.inr (Or.inl h))),
    lpNorm_pos hp0 (fun h => hinput (Or.inr (Or.inr h))),
    lpNorm_pos hp0 (fun h => hpair (Or.inl h)),
    lpNorm_pos hp0 (fun h => hpair (Or.inr (Or.inl h))),
    lpNorm_pos hp0 (fun h => hpair (Or.inr (Or.inr h))), lpNorm_pos hp0 htotal⟩

/-- An actual sharp triple can be normalized by its positive total norm. -/
theorem sharpReciprocal_attained_total_one {p : ℝ} (hp : criticalExponent < p) :
    ∃ x y z : Fin 3 → ℝ, lpNorm p (x + y + z) = 1 ∧
      0 < tripleGap (lpNorm p) x y z ∧ gapQuotient p x y z = sharpReciprocal p ∧
      0 < lpNorm p x ∧ 0 < lpNorm p y ∧ 0 < lpNorm p z ∧
      0 < lpNorm p (x + y) ∧ 0 < lpNorm p (x + z) ∧ 0 < lpNorm p (y + z) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨x, y, z, _hS, hD, hq⟩ := sharpReciprocal_attained hp
  have hlt : gapQuotient p x y z < 1 :=
    hq.trans_lt (sharpReciprocal_pos_and_lt_one hp).2
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, hT⟩ :=
    positive_lengths_of_gapQuotient_lt_one hp1 x y z hD hlt
  let t := 1 / lpNorm p (x + y + z)
  have ht : 0 < t := one_div_pos.mpr hT
  have hd : tripleGap (lpNorm p) (t • x) (t • y) (t • z) =
      t * tripleGap (lpNorm p) x y z := by
    simp only [tripleGap, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    ring
  have hn : pairGapSum (lpNorm p) (t • x) (t • y) (t • z) =
      t * pairGapSum (lpNorm p) x y z := by
    simp only [pairGapSum, pairGap, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    ring
  have hscale (v : Fin 3 → ℝ) (hv : 0 < lpNorm p v) : 0 < lpNorm p (t • v) := by
    rw [lpNorm_smul hp0, abs_of_pos ht]
    exact mul_pos ht hv
  refine ⟨t • x, t • y, t • z, ?_, ?_, ?_,
    hscale x hx, hscale y hy, hscale z hz, ?_, ?_, ?_⟩
  · rw [← smul_add, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    exact one_div_mul_cancel hT.ne'
  · rw [hd]
    exact mul_pos ht hD
  · calc
      gapQuotient p (t • x) (t • y) (t • z) = gapQuotient p x y z := by
        unfold gapQuotient
        rw [hn, hd]
        field_simp [ht.ne', hD.ne']
      _ = sharpReciprocal p := hq
  · simpa only [smul_add] using hscale (x + y) hxy
  · simpa only [smul_add] using hscale (x + z) hxz
  · simpa only [smul_add] using hscale (y + z) hyz

end HlawkaSchatten.AboveExponent
