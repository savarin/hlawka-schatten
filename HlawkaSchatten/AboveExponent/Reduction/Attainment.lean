/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.SharpReciprocal
public import HlawkaSchatten.AboveExponent.Reduction.Secant
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.FinCases

/-!
# Attainment at each fixed exponent

A quotient below one stays away from the zero triple gap after the
input-size sum is normalized to one. Its minimum is therefore taken on
a compact closed cut. No continuity of the minimum in the exponent is used.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set Filter
open scoped Topology

private abbrev RealTriple := Fin 3 → Fin 3 → ℝ

private def normalizedCut (p v : ℝ) : Set RealTriple :=
  {X | inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) = 1 ∧
    lpNorm p (X 0 + X 1 + X 2) ≤ v}

private noncomputable def tripleQuotient (p : ℝ) (X : RealTriple) : ℝ :=
  gapQuotient p (X 0) (X 1) (X 2)

private theorem normalize_positive_gap {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (hD : 0 < tripleGap (lpNorm p) x y z) :
    ∃ a b c : Fin 3 → ℝ, inputSizeSum (lpNorm p) a b c = 1 ∧
      0 < tripleGap (lpNorm p) a b c ∧ gapQuotient p a b c = gapQuotient p x y z := by
  let S := inputSizeSum (lpNorm p) x y z
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 < S := by
    rw [tripleGap_eq_cost] at hD
    exact (lpNorm_nonneg p (x + y + z)).trans_lt (sub_pos.mp hD)
  let t := 1 / S
  have ht : 0 < t := one_div_pos.mpr hS
  have hs : inputSizeSum (lpNorm p) (t • x) (t • y) (t • z) = t * S := by
    simp only [inputSizeSum, lpNorm_smul hp0, abs_of_pos ht]
    dsimp [S, inputSizeSum]
    ring
  have hd : tripleGap (lpNorm p) (t • x) (t • y) (t • z) =
      t * tripleGap (lpNorm p) x y z := by
    simp only [tripleGap, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    ring
  have hn : pairGapSum (lpNorm p) (t • x) (t • y) (t • z) =
      t * pairGapSum (lpNorm p) x y z := by
    simp only [pairGapSum, pairGap, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    ring
  refine ⟨t • x, t • y, t • z, ?_, ?_, ?_⟩
  · rw [hs]
    exact one_div_mul_cancel hS.ne'
  · rw [hd]
    exact mul_pos ht hD
  · unfold gapQuotient
    rw [hn, hd]
    field_simp [ht.ne', hD.ne']

private theorem nonzero_inputs_of_quotient_lt_one {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (hD : 0 < tripleGap (lpNorm p) x y z)
    (hq : gapQuotient p x y z < 1) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hbad (hz : x = 0 ∨ y = 0 ∨ z = 0) : False := by
    have he := pairGapSum_eq_tripleGap_of_zero_input hp x y z hz
    have hq1 : gapQuotient p x y z = 1 := by
      rw [gapQuotient, he, div_self hD.ne']
    linarith
  exact ⟨fun hx => hbad (Or.inl hx), fun hy => hbad (Or.inr (Or.inl hy)),
    fun hz => hbad (Or.inr (Or.inr hz))⟩

private theorem fixed_secant_cut {p c : ℝ} (hp : 2 < p) (hc : c < 1) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ v₀ < 1 ∧
      ∀ v : ℝ, v₀ < v → v < 1 → c < secantAverage p v := by
  have hpath : Continuous (fun v : ℝ => (p, v)) :=
    continuous_const.prodMk continuous_id
  have hopen : IsOpen {z : ℝ × ℝ | 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have hpt : (p, (1 : ℝ)) ∈ {z : ℝ × ℝ | 2 < z.1} := hp
  have hjoint : ContinuousAt (fun z : ℝ × ℝ => secantAverage z.1 z.2) (p, 1) :=
    continuousOn_secantAverage.continuousAt (hopen.mem_nhds hpt)
  have hcont : ContinuousAt (fun v : ℝ => secantAverage p v) 1 :=
    hjoint.comp hpath.continuousAt
  have ht : Tendsto (fun v : ℝ => secantAverage p v) (𝓝 1) (𝓝 1) := by
    simpa only [secantAverage_one hp] using hcont.tendsto
  have he : ∀ᶠ v in 𝓝 (1 : ℝ), c < secantAverage p v :=
    ht.eventually (eventually_gt_nhds hc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  let v₀ := max (1 / 2 : ℝ) (1 - ε / 2)
  have hvpos : 0 < v₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hvlt : v₀ < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨v₀, hvpos, hvlt, ?_⟩
  intro v hv hv1
  apply hball
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv1.le)]
  have hvbase : 1 - ε / 2 ≤ v₀ := le_max_right _ _
  linarith

private theorem total_le_cut_of_quotient_le {p c v₀ : ℝ} (hp : 2 < p) (hc : c < 1)
    (hcut : ∀ v : ℝ, v₀ < v → v < 1 → c < secantAverage p v)
    (x y z : Fin 3 → ℝ) (hS : inputSizeSum (lpNorm p) x y z = 1)
    (hD : 0 < tripleGap (lpNorm p) x y z) (hq : gapQuotient p x y z ≤ c) :
    lpNorm p (x + y + z) ≤ v₀ := by
  have hp1 : 1 < p := by linarith
  have hn := nonzero_inputs_of_quotient_lt_one hp1 x y z hD (hq.trans_lt hc)
  have hT0 := lpNorm_nonneg p (x + y + z)
  have hT1 : lpNorm p (x + y + z) < 1 := by
    rw [tripleGap_eq_cost, hS] at hD
    linarith
  have hsec : secantAverage p (lpNorm p (x + y + z)) ≤ gapQuotient p x y z := by
    rw [secantAverage_eq_quotient hp hT0 (ne_of_lt hT1)]
    simpa only [scalarEnvelopeRoot, gapQuotient] using
      normalizedSecant_le_gapQuotient hp1 x y z hn.1 hn.2.1 hn.2.2 hS hT1
  by_contra h
  have hh := hcut _ (lt_of_not_ge h) hT1
  linarith

private theorem continuous_inputSizeTriple {p : ℝ} (hp : 0 < p) :
    Continuous (fun X : RealTriple => inputSizeSum (lpNorm p) (X 0) (X 1) (X 2)) := by
  exact (((continuous_lpNorm hp).comp (continuous_apply 0)).add
    ((continuous_lpNorm hp).comp (continuous_apply 1))).add
      ((continuous_lpNorm hp).comp (continuous_apply 2))

private theorem continuous_totalTriple {p : ℝ} (hp : 0 < p) :
    Continuous (fun X : RealTriple => lpNorm p (X 0 + X 1 + X 2)) :=
  (continuous_lpNorm hp).comp
    (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))

private theorem isCompact_normalizedCut {p : ℝ} (hp : 1 < p) (v₀ : ℝ) :
    IsCompact (normalizedCut p v₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hclosed : IsClosed (normalizedCut p v₀) :=
    (isClosed_eq (continuous_inputSizeTriple hp0) continuous_const).inter
      (isClosed_le (continuous_totalTriple hp0) continuous_const)
  have hsub : normalizedCut p v₀ ⊆
      Icc (fun (_ : Fin 3) (_ : Fin 3) => (-1 : ℝ)) (fun _ _ => (1 : ℝ)) := by
    intro X hX
    have hn0 := lpNorm_nonneg p (X 0)
    have hn1 := lpNorm_nonneg p (X 1)
    have hn2 := lpNorm_nonneg p (X 2)
    have hS := hX.1
    have hrow (i : Fin 3) : lpNorm p (X i) ≤ 1 := by
      unfold inputSizeSum at hS
      fin_cases i
      · change lpNorm p (X 0) ≤ 1
        linarith
      · change lpNorm p (X 1) ≤ 1
        linarith
      · change lpNorm p (X 2) ≤ 1
        linarith
    have hentry (i j : Fin 3) : -1 ≤ X i j ∧ X i j ≤ 1 := by
      apply abs_le.mp
      simpa only [Real.norm_eq_abs] using (norm_apply_le_lpNorm hp.le (X i) j).trans (hrow i)
    exact ⟨fun i j => (hentry i j).1, fun i j => (hentry i j).2⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private theorem continuousOn_cutQuotient {p v₀ : ℝ} (hp : 1 < p) (hv₀ : v₀ < 1) :
    ContinuousOn (tripleQuotient p) (normalizedCut p v₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS := continuous_inputSizeTriple hp0
  have hT := continuous_totalTriple hp0
  have hP : Continuous (fun X : RealTriple => pairSizeSum (lpNorm p) (X 0) (X 1) (X 2)) :=
    (((continuous_lpNorm hp0).comp ((continuous_apply 0).add (continuous_apply 1))).add
      ((continuous_lpNorm hp0).comp ((continuous_apply 0).add (continuous_apply 2)))).add
        ((continuous_lpNorm hp0).comp ((continuous_apply 1).add (continuous_apply 2)))
  have hn : Continuous (fun X : RealTriple =>
      2 * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) -
        pairSizeSum (lpNorm p) (X 0) (X 1) (X 2)) := (continuous_const.mul hS).sub hP
  have hd := hS.sub hT
  have hq : ContinuousOn (fun X : RealTriple =>
      (2 * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) -
        pairSizeSum (lpNorm p) (X 0) (X 1) (X 2)) /
      (inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) -
        lpNorm p (X 0 + X 1 + X 2))) (normalizedCut p v₀) :=
    hn.continuousOn.div hd.continuousOn (fun X hX => by
      change inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) -
        lpNorm p (X 0 + X 1 + X 2) ≠ 0
      rw [hX.1]
      exact (sub_pos.mpr (hX.2.trans_lt hv₀)).ne')
  have heq : tripleQuotient p = (fun X : RealTriple =>
      (2 * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) -
        pairSizeSum (lpNorm p) (X 0) (X 1) (X 2)) /
      (inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) -
        lpNorm p (X 0 + X 1 + X 2))) := by
    funext X
    simp only [tripleQuotient, gapQuotient, pairGapSum_eq_cost, tripleGap_eq_cost]
  rw [heq]
  exact hq

/-- At each fixed exponent, a normalized positive-gap triple attains the full infimum. -/
theorem sharpReciprocal_attained {p : ℝ} (hp : criticalExponent < p) :
    ∃ x y z : Fin 3 → ℝ, inputSizeSum (lpNorm p) x y z = 1 ∧
      0 < tripleGap (lpNorm p) x y z ∧ gapQuotient p x y z = sharpReciprocal p := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hl := sharpReciprocal_pos_and_lt_one hp
  let c := (sharpReciprocal p + 1) / 2
  have hlc : sharpReciprocal p < c := by dsimp [c]; linarith [hl.2]
  have hc : c < 1 := by dsimp [c]; linarith [hl.2]
  obtain ⟨v₀, _hvpos, hvlt, hcut⟩ := fixed_secant_cut hp2 hc
  obtain ⟨v, hv, hvc⟩ := exists_lt_of_csInf_lt (reciprocalValues_nonempty hp1) hlc
  obtain ⟨x, y, z, hD, hqv⟩ := hv
  obtain ⟨a, b, d, hS, hDa, hqa⟩ := normalize_positive_gap hp1 x y z hD
  have hqc : gapQuotient p a b d < c := hqa.trans_lt (hqv.trans_lt hvc)
  let X₀ : RealTriple := ![a, b, d]
  have hX₀ : X₀ ∈ normalizedCut p v₀ := by
    constructor
    · simpa [X₀] using hS
    · simpa [X₀] using total_le_cut_of_quotient_le hp2 hc hcut a b d hS hDa hqc.le
  have hq₀ : tripleQuotient p X₀ < c := by simpa [tripleQuotient, X₀] using hqc
  obtain ⟨X, hX, hmin⟩ := (isCompact_normalizedCut hp1 v₀).exists_isMinOn
    ⟨X₀, hX₀⟩ (continuousOn_cutQuotient hp1 hvlt)
  have hminc : tripleQuotient p X < c := (hmin hX₀).trans_lt hq₀
  have hDX : 0 < tripleGap (lpNorm p) (X 0) (X 1) (X 2) := by
    rw [tripleGap_eq_cost, hX.1]
    exact sub_pos.mpr (hX.2.trans_lt hvlt)
  have hLower : tripleQuotient p X ≤ sharpReciprocal p := by
    apply le_csInf (reciprocalValues_nonempty hp1)
    rintro v ⟨x, y, z, hD, hqv⟩
    by_cases hqc : gapQuotient p x y z ≤ c
    · obtain ⟨a, b, d, hS, hDa, hqa⟩ := normalize_positive_gap hp1 x y z hD
      let Y : RealTriple := ![a, b, d]
      have hY : Y ∈ normalizedCut p v₀ := by
        constructor
        · simpa [Y] using hS
        · have hqac : gapQuotient p a b d ≤ c := hqa.trans_le hqc
          simpa [Y] using total_le_cut_of_quotient_le hp2 hc hcut a b d hS hDa hqac
      have hh := hmin hY
      change tripleQuotient p X ≤ tripleQuotient p Y at hh
      have hqY : tripleQuotient p Y = v := by
        simpa [tripleQuotient, Y] using hqa.trans hqv
      rw [hqY] at hh
      exact hh
    · rw [← hqv]
      exact hminc.le.trans (lt_of_not_ge hqc).le
  have hUpper := sharpReciprocal_le_gapQuotient hp1 (X 0) (X 1) (X 2) hDX
  exact ⟨X 0, X 1, X 2, hX.1, hDX, le_antisymm hLower hUpper⟩

end HlawkaSchatten.AboveExponent
