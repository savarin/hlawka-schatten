/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainLowPayloads
public import HlawkaSchatten.AboveExponent.Checks.CornerHull.Geometry

/-! Same indexed payload hull, certified by integer plane triples. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.CornerHull

def cornerRows : List Row := [
  ⟨⟨25,0,0⟩,16⟩,
  ⟨⟨(-25),0,0⟩,(-21)⟩,
  ⟨⟨0,1,0⟩,0⟩,
  ⟨⟨0,(-50),0⟩,(-19)⟩,
  ⟨⟨0,0,1⟩,0⟩,
  ⟨⟨0,0,(-50)⟩,(-23)⟩,
  ⟨⟨1,(-1),0⟩,0⟩,
  ⟨⟨1,1,1⟩,1⟩,
  ⟨⟨25,25,0⟩,4⟩,
  ⟨⟨0,25,25⟩,4⟩,
  ⟨⟨50,(-19),(-19)⟩,(-19)⟩,
  ⟨⟨(-19),50,(-19)⟩,(-19)⟩,
  ⟨⟨(-19),(-19),50⟩,(-19)⟩]
def cornerPoints : List QPoint := [
  ⟨⟨16,0,9⟩,⟨25,1,25⟩⟩,
  ⟨⟨16,19,23⟩,⟨25,500,50⟩⟩,
  ⟨⟨16,9,0⟩,⟨25,25,1⟩⟩,
  ⟨⟨16,19,19⟩,⟨25,50,2500⟩⟩,
  ⟨⟨16,19,23⟩,⟨25,50,50⟩⟩,
  ⟨⟨21,0,4⟩,⟨25,1,25⟩⟩,
  ⟨⟨21,57,23⟩,⟨25,500,50⟩⟩,
  ⟨⟨21,4,0⟩,⟨25,25,1⟩⟩,
  ⟨⟨21,19,209⟩,⟨25,50,2500⟩⟩,
  ⟨⟨21,19,23⟩,⟨25,50,50⟩⟩]

private theorem box_caps : CapCert cornerRows := by
  refine ⟨_,_,_,_,_,_,_,rfl,?_⟩
  unfold AxisCaps
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem corners_checked : cornerCheck cornerRows cornerPoints=true := by
  decide +kernel

private theorem indexed_points (v : Fin 10) : cornerPoints.get v=
    (![⟨⟨16,0,9⟩,⟨25,1,25⟩⟩, ⟨⟨16,19,23⟩,⟨25,500,50⟩⟩, ⟨⟨16,9,0⟩,⟨25,25,1⟩⟩, ⟨⟨16,19,19⟩,⟨25,50,2500⟩⟩, ⟨⟨16,19,23⟩,⟨25,50,50⟩⟩, ⟨⟨21,0,4⟩,⟨25,1,25⟩⟩, ⟨⟨21,57,23⟩,⟨25,500,50⟩⟩, ⟨⟨21,4,0⟩,⟨25,25,1⟩⟩, ⟨⟨21,19,209⟩,⟨25,50,2500⟩⟩, ⟨⟨21,19,23⟩,⟨25,50,50⟩⟩] : Fin 10 → QPoint) v := by
  fin_cases v <;> rfl

private theorem payload_points (v : Fin 10) (j : Fin 3) :
    (cornerPoints.get v).real j=((lowCellPayload001.parameters v).point j:ℝ) := by
  change (cornerPoints.get v).real j=
    (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params9] : Fin 10 → LowParameters) v).point j:ℝ)
  rw [indexed_points v]
  fin_cases v <;> fin_cases j <;>
    norm_num [cornerPoints,QPoint.real,lowCellPayload001,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params0,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params1,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params2,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params3,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params4,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params5,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params6,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params7,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params8,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params9]

theorem hull (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin lowCellPayload001.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j : Fin 3, (∑ i, w i * ((lowCellPayload001.parameters i).point j : ℝ)) =
          (![a, b, m] : Fin 3 → ℝ) j := by
  have hx : (![a,b,m]:R3)∈poly cornerRows := by
    intro r hr
    simp only [cornerRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [linear] <;> linarith [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  obtain ⟨w,hw,hsum,hpoint⟩ :=
    cover_of_corners cornerRows cornerPoints box_caps corners_checked (![a,b,m]:R3) hx
  refine ⟨w,hw,hsum,?_⟩
  change ∀j : Fin 3,(∑i : Fin 10,w i*((lowCellPayload001.parameters i).point j:ℝ))=
    (![a,b,m]:R3) j
  intro j
  have hp : (∑i : Fin 10,w i*(cornerPoints.get i).real j)=(![a,b,m]:R3) j := hpoint j
  simpa only [payload_points] using hp

end HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell001
