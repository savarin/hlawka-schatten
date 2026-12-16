/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakPayloads
public import HlawkaSchatten.AboveExponent.Checks.CornerHull.Geometry

/-! Same indexed payload hull, certified by integer plane triples. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent.Checks.CornerHull

def cornerRows : List Row := [
  ⟨⟨10,0,0⟩,7⟩,
  ⟨⟨(-1),0,0⟩,(-1)⟩,
  ⟨⟨0,10,0⟩,7⟩,
  ⟨⟨0,(-1),0⟩,(-1)⟩,
  ⟨⟨0,0,50⟩,19⟩,
  ⟨⟨0,0,(-5)⟩,(-3)⟩,
  ⟨⟨1,(-1),0⟩,0⟩]
def cornerPoints : List QPoint := [
  ⟨⟨7,7,19⟩,⟨10,10,50⟩⟩,
  ⟨⟨7,7,3⟩,⟨10,10,5⟩⟩,
  ⟨⟨1,7,19⟩,⟨1,10,50⟩⟩,
  ⟨⟨1,7,3⟩,⟨1,10,5⟩⟩,
  ⟨⟨1,1,19⟩,⟨1,1,50⟩⟩,
  ⟨⟨1,1,3⟩,⟨1,1,5⟩⟩]

private theorem box_caps : CapCert cornerRows := by
  refine ⟨_,_,_,_,_,_,_,rfl,?_⟩
  unfold AxisCaps
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem corners_checked : cornerCheck cornerRows cornerPoints=true := by
  decide +kernel

private theorem indexed_points (v : Fin 6) : cornerPoints.get v=
    (![⟨⟨7,7,19⟩,⟨10,10,50⟩⟩, ⟨⟨7,7,3⟩,⟨10,10,5⟩⟩, ⟨⟨1,7,19⟩,⟨1,10,50⟩⟩, ⟨⟨1,7,3⟩,⟨1,10,5⟩⟩, ⟨⟨1,1,19⟩,⟨1,1,50⟩⟩, ⟨⟨1,1,3⟩,⟨1,1,5⟩⟩] : Fin 6 → QPoint) v := by
  fin_cases v <;> rfl

private theorem payload_points (v : Fin 6) (j : Fin 3) :
    (cornerPoints.get v).real j=((peakCellPayload004.parameters v).point j:ℝ) := by
  change (cornerPoints.get v).real j=
    (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5] : Fin 6 → PeakParameters) v).point j:ℝ)
  rw [indexed_points v]
  fin_cases v <;> fin_cases j <;>
    norm_num [cornerPoints,QPoint.real,peakCellPayload004,
      HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0,
      HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1,
      HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2,
      HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3,
      HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4,
      HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5]

theorem hull (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (7 / 10 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (19 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin peakCellPayload004.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((peakCellPayload004.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  have hx : (![a,b,m]:R3)∈poly cornerRows := by
    intro r hr
    simp only [cornerRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [linear] <;> linarith [h0,h1,h2,h3,h4,h5,h6]
  obtain ⟨w,hw,hsum,hpoint⟩ :=
    cover_of_corners cornerRows cornerPoints box_caps corners_checked (![a,b,m]:R3) hx
  refine ⟨w,hw,hsum,?_⟩
  change ∀j : Fin 3,(∑i : Fin 6,w i*((peakCellPayload004.parameters i).point j:ℝ))=
    (![a,b,m]:R3) j
  intro j
  have hp : (∑i : Fin 6,w i*(cornerPoints.get i).real j)=(![a,b,m]:R3) j := hpoint j
  simpa only [payload_points] using hp

end HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell004
