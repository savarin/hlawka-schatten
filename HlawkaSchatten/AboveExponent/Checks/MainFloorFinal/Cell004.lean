module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch011
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(1457 / 12500), (23287 / 50000), (1456 / 3125)]
def params0 : FloorParameters :=
  ⟨4,0,![(21 / 25), (2 / 25), (2 / 25)],xyz,(73 / 200),(89383 / 390625),(69351 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked511 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow511.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked512 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow512.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked513 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow513.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked514 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow514.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked515 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow515.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨4,1,![(21 / 25), (4 / 25), (0 / 1)],xyz,(9177 / 25000),(71407 / 390625),(3291 / 12500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked516 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow516.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked517 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow517.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked518 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow518.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked519 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow519.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked520 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow520.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨4,2,![(21 / 25), (6 / 25), (19 / 625)],xyz,(118019 / 312500),(55447 / 390625),(1941241 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked521 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow521.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked522 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow522.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked523 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow523.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked524 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow524.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked525 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow525.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨4,3,![(21 / 25), (6 / 25), (6 / 25)],xyz,(1969 / 5000),(55447 / 390625),(45759 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked526 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow526.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked527 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow527.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked528 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow528.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked529 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow529.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked530 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow530.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨4,4,![(1 / 1), (2 / 25), (2 / 25)],xyz,(1957 / 5000),(89383 / 390625),(73951 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked531 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow531.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked532 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow532.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked533 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow533.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked534 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow534.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked535 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow535.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨4,5,![(1 / 1), (8 / 69), (76 / 1725)],xyz,(676777 / 1725000),(68607 / 330625),(15206723 / 59512500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked536 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow536.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked537 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow537.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked538 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow538.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked539 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow539.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked540 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow540.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨4,6,![(1 / 1), (6 / 25), (57 / 625)],xyz,(31933 / 78125),(55447 / 390625),(1824973 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked541 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow541.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked542 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow542.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked543 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow543.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked544 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow544.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked545 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow545.row = true := by
  decide +kernel
def params7 : FloorParameters :=
  ⟨4,7,![(1 / 1), (6 / 25), (6 / 25)],xyz,(2101 / 5000),(55447 / 390625),(50359 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked546 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow546.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked547 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow547.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked548 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow548.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked549 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow549.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked550 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow550.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004
