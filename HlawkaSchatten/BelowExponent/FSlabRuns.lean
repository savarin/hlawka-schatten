/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.FSlabSchedule
public import HlawkaSchatten.BelowExponent.FSlabData.Knot0Weight21
public import HlawkaSchatten.BelowExponent.FSlabData.Knot28Weight21
public import HlawkaSchatten.BelowExponent.FSlabData.Knot28Weight23
public import HlawkaSchatten.BelowExponent.FSlabData.Knot90Weight23
public import HlawkaSchatten.BelowExponent.FSlabData.Knot90Weight25
public import HlawkaSchatten.BelowExponent.FSlabData.Knot122Weight25
public import HlawkaSchatten.BelowExponent.FSlabData.Knot122Weight27
public import HlawkaSchatten.BelowExponent.FSlabData.Knot156Weight27

/-!
# The F strip from four constant-weight runs

The slab weight `fSlabWeight` is constant on the knot runs `[0, 28]`, `[28, 90]`, `[90, 122]`
and `[122, 156]`. At a fixed weight and imbalance the balanced facet gap is controlled by its
values at two lengths (`balancedFacetGap_nonneg_lerp`, which needs no width bound), so the
checked charts at the two ends of each run give the closed endpoint bound at every knot of the
run. Only the eight end knot files are imported.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section

namespace HlawkaSchatten.BelowExponent.FSlabCheck

/-- The closed endpoint bound at one slab end, from the charts of its two imbalance bands.
This is the body of `endpoints_of_checked` at a fixed slab and end. -/
theorem endpoint_of_checked (i : Fin 156) (cap : Bool)
    (checked : ∀ high, HasCheckedCharts (endpointBand i cap high)) :
    ∀ e p s z : ℝ, 0 ≤ e → e ≤ 1 / 2 →
      0 ≤ balancedFacetGap criticalQ (fSlabWeight i : ℝ)
        (fSlabKnot (if cap then i.succ else i.castSucc) : ℝ) e p s z := by
  intro e p s z he₀ he₁
  let K := if cap then i.succ else i.castSucc
  let l := (fSlabKnot K : ℝ)
  let μ := (fSlabWeight i : ℝ)
  have hL := fSlabKnot_bounds K
  have hl₀ : 74/4096 ≤ l := by
    have hh := (Rat.cast_le (K := ℝ)).2 hL.1
    simpa [l] using hh
  have hl₁ : l ≤ 7/125 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hL.2
    simpa [l] using hh
  have hw := fSlabWeight_bounds i cap
  have hm₀ : 21/100 ≤ μ := by
    have hh := (Rat.cast_le (K := ℝ)).2 hw.1
    simpa [μ] using hh
  have hm₁ : μ ≤ 27/100 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hw.2.1
    simpa [μ] using hh
  have hml : 37/200 ≤ μ-l := by
    have hh := (Rat.cast_le (K := ℝ)).2 hw.2.2
    simpa [μ,l,K] using hh
  have hedges (high : Bool) :
      FBandRows l μ (if high then 1/4 else 0) (if high then 1/2 else 1/4) := by
    obtain ⟨trees, ht⟩ := checked high
    let P := endpointBand i cap high
    have hRows := fBandRows_of_checked P (show P.weight ≤ 100 from fSlabWeightNum_le i) trees ht
    have hl : len P = l := len_eq P
    have hm : mu P = μ := by simp [mu,P,endpointBand,μ,fSlabWeight]
    have hlow : imbalanceAt P false = if high then 1/4 else 0 := imbalanceAt_low P
    have hhigh : imbalanceAt P true = if high then 1/2 else 1/4 := imbalanceAt_high P
    rwa [hl,hm,hlow,hhigh] at hRows
  apply (weightedRow_balancedFacet_iff criticalQ μ l e p s z).1
  rcases le_total e (1/4:ℝ) with he | he
  · exact weightedRow_fBand hl₀ hl₁ hm₀ hm₁ hml le_rfl (by norm_num) he₀ he (hedges false) _
  · exact weightedRow_fBand hl₀ hl₁ hm₀ hm₁ hml (by norm_num) le_rfl he he₁ (hedges true) _

theorem run0_lo : ∀ high, HasCheckedCharts (endpointBand 0 false high) := by
  intro high
  cases high
  · exact checkedOfCharts k0w21LowChart0_ok k0w21LowChart1_ok k0w21LowChart2_ok
  · exact checkedOfCharts k0w21HighChart0_ok k0w21HighChart1_ok k0w21HighChart2_ok

theorem run0_hi : ∀ high, HasCheckedCharts (endpointBand 27 true high) := by
  intro high
  cases high
  · exact checkedOfCharts k28w21LowChart0_ok k28w21LowChart1_ok k28w21LowChart2_ok
  · exact checkedOfCharts k28w21HighChart0_ok k28w21HighChart1_ok k28w21HighChart2_ok

theorem run1_lo : ∀ high, HasCheckedCharts (endpointBand 28 false high) := by
  intro high
  cases high
  · exact checkedOfCharts k28w23LowChart0_ok k28w23LowChart1_ok k28w23LowChart2_ok
  · exact checkedOfCharts k28w23HighChart0_ok k28w23HighChart1_ok k28w23HighChart2_ok

theorem run1_hi : ∀ high, HasCheckedCharts (endpointBand 89 true high) := by
  intro high
  cases high
  · exact checkedOfCharts k90w23LowChart0_ok k90w23LowChart1_ok k90w23LowChart2_ok
  · exact checkedOfCharts k90w23HighChart0_ok k90w23HighChart1_ok k90w23HighChart2_ok

theorem run2_lo : ∀ high, HasCheckedCharts (endpointBand 90 false high) := by
  intro high
  cases high
  · exact checkedOfCharts k90w25LowChart0_ok k90w25LowChart1_ok k90w25LowChart2_ok
  · exact checkedOfCharts k90w25HighChart0_ok k90w25HighChart1_ok k90w25HighChart2_ok

theorem run2_hi : ∀ high, HasCheckedCharts (endpointBand 121 true high) := by
  intro high
  cases high
  · exact checkedOfCharts k122w25LowChart0_ok k122w25LowChart1_ok k122w25LowChart2_ok
  · exact checkedOfCharts k122w25HighChart0_ok k122w25HighChart1_ok k122w25HighChart2_ok

theorem run3_lo : ∀ high, HasCheckedCharts (endpointBand 122 false high) := by
  intro high
  cases high
  · exact checkedOfCharts k122w27LowChart0_ok k122w27LowChart1_ok k122w27LowChart2_ok
  · exact checkedOfCharts k122w27HighChart0_ok k122w27HighChart1_ok k122w27HighChart2_ok

theorem run3_hi : ∀ high, HasCheckedCharts (endpointBand 155 true high) := by
  intro high
  cases high
  · exact checkedOfCharts k156w27LowChart0_ok k156w27LowChart1_ok k156w27LowChart2_ok
  · exact checkedOfCharts k156w27HighChart0_ok k156w27HighChart1_ok k156w27HighChart2_ok

/-- The first slab of the constant-weight run containing slab `i`. -/
def runLo (i : Fin 156) : Fin 156 :=
  if i.val < 28 then 0 else if i.val < 90 then 28 else if i.val < 122 then 90 else 122

/-- The last slab of the constant-weight run containing slab `i`. -/
def runHi (i : Fin 156) : Fin 156 :=
  if i.val < 28 then 27 else if i.val < 90 then 89 else if i.val < 122 then 121 else 155

set_option maxRecDepth 16000 in
/-- Each slab has its run's weight, and each slab end lies between the run's two ends. -/
theorem run_facts : ∀ (i : Fin 156) (cap : Bool),
    fSlabWeight (runLo i) = fSlabWeight i ∧ fSlabWeight (runHi i) = fSlabWeight i ∧
      fSlabKnot (if false then (runLo i).succ else (runLo i).castSucc) ≤
        fSlabKnot (if cap then i.succ else i.castSucc) ∧
      fSlabKnot (if cap then i.succ else i.castSucc) ≤
        fSlabKnot (if true then (runHi i).succ else (runHi i).castSucc) := by
  decide +kernel

theorem run_checked (i : Fin 156) :
    (∀ high, HasCheckedCharts (endpointBand (runLo i) false high)) ∧
      ∀ high, HasCheckedCharts (endpointBand (runHi i) true high) := by
  have h : (runLo i = 0 ∧ runHi i = 27) ∨ (runLo i = 28 ∧ runHi i = 89) ∨
      (runLo i = 90 ∧ runHi i = 121) ∨ (runLo i = 122 ∧ runHi i = 155) := by
    unfold runLo runHi
    split_ifs <;> simp
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁]
  · exact ⟨run0_lo, run0_hi⟩
  · exact ⟨run1_lo, run1_hi⟩
  · exact ⟨run2_lo, run2_hi⟩
  · exact ⟨run3_lo, run3_hi⟩

/-- Every closed slab endpoint, from the two ends of its constant-weight run. -/
theorem endpoints_of_runs : FSlabEndpoints (fun i => (fSlabWeight i : ℝ)) := by
  intro i cap e p s z he₀ he₁
  show 0 ≤ balancedFacetGap criticalQ (fSlabWeight i : ℝ)
    (fSlabKnot (if cap then i.succ else i.castSucc) : ℝ) e p s z
  obtain ⟨hwlo, hwhi, hk₀, hk₁⟩ := run_facts i cap
  obtain ⟨clo, chi⟩ := run_checked i
  have hq : 1 ≤ criticalQ :=
    (by norm_num : (1 : ℝ) ≤ 1054 / 665).trans criticalQ_bracket.1.le
  have hb := fSlabWeight_bounds i false
  have hlo : (21/100:ℝ) ≤ (fSlabWeight i : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).2 hb.1
  have hhi : (fSlabWeight i : ℝ) ≤ (27/100:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hb.2.1
  have h₀ := (Rat.cast_le (K := ℝ)).2 hk₀
  have h₁ := (Rat.cast_le (K := ℝ)).2 hk₁
  obtain ⟨w, hw, hl⟩ := exists_interval_lerp h₀ h₁
  rw [hl]
  have he : |e| ≤ 1 := by rw [abs_of_nonneg he₀]; linarith
  have g₀ := endpoint_of_checked (runLo i) false clo e p s z he₀ he₁
  have g₁ := endpoint_of_checked (runHi i) true chi e p s z he₀ he₁
  rw [hwlo] at g₀
  rw [hwhi] at g₁
  exact balancedFacetGap_nonneg_lerp hq hw.1 hw.2 (by linarith only [hlo]) (by linarith only [hhi])
    he g₀ g₁

end HlawkaSchatten.BelowExponent.FSlabCheck

namespace HlawkaSchatten.BelowExponent

open FSlabCheck in
/-- The facet-strip row bound from the four constant-weight runs; same statement as
`rowAt_facetStrip_balanced`. -/
theorem rowAt_facetStrip_runs {t : Profile} (ht : OrderedInterior t)
    (hf₀ : 1 / 64 ≤ facetCoord t) (hf₁ : facetCoord t ≤ 1 / 20)
    (hτ : tau t ≤ 3 / 4) (hd : t 3 ≤ 1 / 400) : RowAt criticalQ t := by
  apply rowAt_facetStrip_of_fSlabEndpoints (fun _ ht => rowAt_g1 ht)
    (fun i => (fSlabWeight i : ℝ)) _ endpoints_of_runs ht hf₀ hf₁ hτ hd
  intro i
  have hb := fSlabWeight_bounds i false
  have hlo : (21/100:ℝ) ≤ (fSlabWeight i : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).2 hb.1
  have hhi : (fSlabWeight i : ℝ) ≤ (27/100:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hb.2.1
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

end HlawkaSchatten.BelowExponent
