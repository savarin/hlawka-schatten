/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorActualDomain
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell000
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell001
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell002
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell003
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell004
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell005
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell006
public import HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell007
/-! # Every failed-floor physical domain enters one complete original hull -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten.AboveExponent.Checks.MainFloor

theorem MainFloorDomain.exists_original_hull {n : Fin 3 → ℝ} (h : MainFloorDomain n) :
    ∃ (c : Fin 8) (w : Fin (floorCellPayloads c).vertexCount → ℝ),
      (∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
      ∀ j,(∑ v,w v*(((floorCellPayloads c).parameters v).point j:ℝ))=n j := by
  obtain ⟨c,hc⟩ := h.exists_original_box
  have hpay (c : Fin 8) (hc : (mainFloorBoxes c).Contains (n 0) (n 1) (n 2)) :
      ∃ w : Fin (floorCellPayloads c).vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*(((floorCellPayloads c).parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j := by
    have ho1 := h.order01
    have ho2 := h.order12
    have hs := h.size
    have hshort := h.short12
    have hdrift := h.drift2
    fin_cases c
    · change ∃ w : Fin floorCellPayload000.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload000.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell000.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload001.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload001.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell001.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload002.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload002.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell002.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload003.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload003.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell003.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload004.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload004.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell004.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload005.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload005.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell005.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload006.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload006.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell006.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload007.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload007.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell007.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
  obtain ⟨w,hw,hs,hn⟩ := hpay c hc
  refine ⟨c,w,hw,hs,?_⟩
  intro j
  have he : (![n 0,n 1,n 2]:Fin 3 → ℝ) j=n j := by fin_cases j <;> rfl
  exact (hn j).trans he

end HlawkaSchatten.AboveExponent
