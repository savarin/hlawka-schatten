/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainPeakActualDomain
public import HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell000
public import HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell001
public import HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell002
public import HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell003
public import HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell004
public import HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell005
/-! # Every actual peak-domain point enters a complete original closed hull -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Checks.MainPeak

theorem MainPeakDomain.exists_original_hull {n : Fin 3 → ℝ} (h : MainPeakDomain n) :
    ∃ (c : Fin 6) (w : Fin (peakCellPayloads c).vertexCount → ℝ),
      (∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
      ∀ j,(∑ v,w v*(((peakCellPayloads c).parameters v).point j:ℝ))=n j := by
  obtain ⟨c,hc⟩ := h.exists_original_box
  have hpay (c : Fin 6) (hc : (mainPeakBoxes c).Contains (n 0) (n 1) (n 2)) :
      ∃ w : Fin (peakCellPayloads c).vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*(((peakCellPayloads c).parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j := by
    have ho := h.ordered
    fin_cases c
    · change ∃ w : Fin peakCellPayload000.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload000.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell000.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload001.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload001.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell001.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload002.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload002.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell002.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload003.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload003.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell003.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload004.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload004.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell004.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload005.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload005.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell005.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
  obtain ⟨w,hw,hs,hn⟩ := hpay c hc
  refine ⟨c,w,hw,hs,?_⟩
  intro j
  have he : (![n 0,n 1,n 2]:Fin 3 → ℝ) j=n j := by fin_cases j <;> rfl
  exact (hn j).trans he

end HlawkaSchatten.AboveExponent
