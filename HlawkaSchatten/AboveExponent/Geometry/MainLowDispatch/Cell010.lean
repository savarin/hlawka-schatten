/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainLowPayloadExclusion
public import HlawkaSchatten.AboveExponent.Geometry.MainLowActualDomain
public import HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell010

/-! Original actual LOW cell10 consumes its complete guarded hull and both literal knots. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell010
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.AboveExponent
open HlawkaSchatten.AboveExponent.Geometry HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Complete actual-cell exclusion; finite checks, angular payment and vertex geometry are internal. -/
theorem exclude {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hdom : MainLowDomain (fun j => lpNorm p (Y.inputs j))
      (Y.columnAbsRatio 2 2 2 ^ (p - 1)))
    (hbox : (mainLowBoxes (10 : Fin 21)).Contains
      (lpNorm p (Y.inputs 0)) (lpNorm p (Y.inputs 1)) (lpNorm p (Y.inputs 2))
      (Y.columnAbsRatio 2 2 2 ^ (p - 1))) : False := by
  let n (j : Fin 3) : ℝ := lpNorm p (Y.inputs j)
  let rho : ℝ := Y.columnAbsRatio 2 2 2 ^ (p - 1)
  change (mainLowBoxes (10 : Fin 21)).Contains (n 0) (n 1) (n 2) rho at hbox
  norm_num [mainLowBoxes, MainLowBox.Contains] at hbox
  rcases hbox with ⟨ha0, ha1, hb0, hb1, hm0, hm1, hr⟩
  have ho := hdom.ordered
  have hs := hdom.size
  have hp01 := hdom.short01
  have hp12 := hdom.short12
  have hd0 := hdom.drift 0
  have hd1 := hdom.drift 1
  have hd2 := hdom.drift 2
  change n 1 ≤ n 0 at ho
  change (1 : ℝ) ≤ ∑ j, n j at hs
  change (4 / 25 : ℝ) ≤ n 0 + n 1 at hp01
  change (4 / 25 : ℝ) ≤ n 1 + n 2 at hp12
  change (-19 / 50 : ℝ) ≤ n 0 - (19 / 50 : ℝ) * ((∑ j, n j) - n 0) at hd0
  change (-19 / 50 : ℝ) ≤ n 1 - (19 / 50 : ℝ) * ((∑ j, n j) - n 1) at hd1
  change (-19 / 50 : ℝ) ≤ n 2 - (19 / 50 : ℝ) * ((∑ j, n j) - n 2) at hd2
  simp only [Fin.sum_univ_three] at hs hd0 hd1 hd2
  have hh : ∃ w : Fin lowCellPayload010.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j : Fin 3, (∑ i, w i * ((lowCellPayload010.parameters i).point j : ℝ)) =
        (![n 0, n 1, n 2] : Fin 3 → ℝ) j := by
    apply Checks.MainLowHulls.Cell010.hull (n 0) (n 1) (n 2)
    all_goals linarith only [ha0, ha1, hb0, hb1, hm0, hm1, ho, hs, hp01, hp12, hd0, hd1, hd2]
  obtain ⟨w, hwn, hws, hn⟩ := hh
  have hn' (j : Fin 3) : lpNorm p (Y.inputs j) =
      ∑ i, w i * ((lowCellPayload010.parameters i).point j : ℝ) := by
    have h := (hn j).symm
    fin_cases j <;> simpa [n] using h
  have htag (v : Fin lowCellPayload010.vertexCount) :
      (lowCellPayload010.parameters v).ProjectionContains rho := by
    rw [LowParameters.ProjectionContains, lowCellPayload010.sameKind v]
    change (1 / 9 : ℝ) ≤ rho
    exact hr.1
  exact Y.not_low_cell_payload hp hp3 hw hD0 hD1 hT hhead lowCellPayload010 w hwn hws hn' htag

end HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell010
