module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch009
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch010
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(6623 / 25000), (18329 / 50000), (23527 / 50000)]
def params0 : FloorParameters :=
  ⟨2,0,![(16 / 25), (19 / 50), (19 / 2500)],xyz,(893313 / 2500000),(32368 / 390625),(7543117 / 31250000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked441 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow441.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked442 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow442.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked443 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow443.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked444 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow444.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked445 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow445.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨2,1,![(16 / 25), (19 / 50), (19 / 50)],xyz,(193 / 500),(32368 / 390625),(43667 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked446 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow446.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked447 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow447.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked448 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow448.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked449 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow449.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked450 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow450.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨2,2,![(16 / 25), (16 / 25), (133 / 1250)],xyz,(489641 / 1250000),(5887 / 390625),(392729 / 1953125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked451 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow451.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked452 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow452.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked453 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow453.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked454 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow454.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked455 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow455.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨2,3,![(16 / 25), (16 / 25), (19 / 50)],xyz,(20639 / 50000),(5887 / 390625),(13819 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked456 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow456.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked457 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow457.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked458 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow458.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked459 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow459.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked460 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow460.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨2,4,![(21 / 25), (19 / 50), (209 / 2500)],xyz,(990443 / 2500000),(32368 / 390625),(7024287 / 31250000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked461 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow461.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked462 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow462.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked463 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow463.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked464 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow464.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked465 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow465.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨2,5,![(21 / 25), (19 / 50), (19 / 50)],xyz,(419 / 1000),(32368 / 390625),(55167 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked466 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow466.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked467 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow467.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked468 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow468.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked469 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow469.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked470 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow470.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨2,6,![(21 / 25), (16 / 25), (114 / 625)],xyz,(269103 / 625000),(5887 / 390625),(1470231 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked471 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow471.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked472 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow472.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked473 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow473.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked474 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow474.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked475 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow475.row = true := by
  decide +kernel
def params7 : FloorParameters :=
  ⟨2,7,![(21 / 25), (16 / 25), (19 / 50)],xyz,(22289 / 50000),(5887 / 390625),(8347 / 78125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked476 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow476.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked477 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow477.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked478 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow478.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked479 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow479.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked480 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow480.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell002
