module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch012
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch013
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(1739 / 6250), (2623 / 6250), (13199 / 25000)]
def params0 : FloorParameters :=
  ⟨6,0,![(21 / 25), (12 / 25), (76 / 625)],xyz,(255877 / 625000),(19663 / 390625),(1637203 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked601 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow601.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked602 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow602.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked603 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow603.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked604 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow604.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked605 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow605.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨6,1,![(21 / 25), (12 / 25), (19 / 50)],xyz,(4293 / 10000),(19663 / 390625),(7454 / 78125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked606 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow606.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked607 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow607.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked608 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow608.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked609 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow609.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked610 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow610.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨6,2,![(21 / 25), (18 / 25), (133 / 625)],xyz,(68929 / 156250),(2023 / 390625),(1397461 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked611 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow611.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked612 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow612.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked613 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow613.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked614 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow614.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked615 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow615.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨6,3,![(21 / 25), (18 / 25), (19 / 50)],xyz,(22701 / 50000),(2023 / 390625),(17587 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked616 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow616.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked617 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow617.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked618 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow618.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked619 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow619.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked620 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow620.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨6,4,![(1 / 1), (12 / 25), (114 / 625)],xyz,(275303 / 625000),(19663 / 390625),(1542367 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked621 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow621.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked622 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow622.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked623 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow623.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked624 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow624.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked625 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow625.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨6,5,![(1 / 1), (12 / 25), (19 / 50)],xyz,(4557 / 10000),(19663 / 390625),(8604 / 78125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked626 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow626.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked627 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow627.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked628 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow628.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked629 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow629.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked630 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow630.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨6,6,![(1 / 1), (18 / 25), (171 / 625)],xyz,(147571 / 312500),(2023 / 390625),(1324057 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked631 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow631.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked632 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow632.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked633 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow633.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked634 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow634.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked635 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow635.row = true := by
  decide +kernel
def params7 : FloorParameters :=
  ⟨6,7,![(1 / 1), (18 / 25), (19 / 50)],xyz,(24021 / 50000),(2023 / 390625),(19887 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked636 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow636.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked637 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow637.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked638 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow638.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked639 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow639.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked640 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow640.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell006
