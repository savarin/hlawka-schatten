/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorPayloads
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7Final
/-! Exact original floor cell7 literal hull; original geometry arithmetic is not replayed. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainFloor

theorem point_identity (v : Fin 7) (j : Fin 3) :
    ((floorCellPayload007.parameters v).point j : ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params0, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params1, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params2, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params3, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params4, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params5, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params6] : Fin 7 → FloorParameters) v).point j : ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [floorCellPayload007,HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.vertices,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params0,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params1,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params2,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params3,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params4,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params5,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params6]

theorem hull (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin floorCellPayload007.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((floorCellPayload007.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hsum,ha,hb,hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.coverage a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨w,hw,hsum,?_⟩
  change ∀ j : Fin 3,(∑ i : Fin 7,w i*(((![HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params0, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params1, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params2, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params3, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params4, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params5, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params6] : Fin 7 → FloorParameters) i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j
  have hpoint (i : Fin 7) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params0, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params1, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params2, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params3, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params4, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params5, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007.params6] : Fin 7 → FloorParameters) i).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.vertices i j := point_identity i j
  intro j
  simp_rw [hpoint]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell007
