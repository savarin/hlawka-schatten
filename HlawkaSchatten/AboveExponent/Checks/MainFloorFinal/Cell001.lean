module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch008
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch009
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(3871 / 25000), (19897 / 50000), (4283 / 10000)]
def params0 : FloorParameters :=
  ⟨1,0,![(16 / 25), (9 / 50), (9 / 50)],xyz,(7 / 20),(67228 / 390625),(97007 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked401 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow401.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked402 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow402.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked403 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow403.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked404 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow404.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked405 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow405.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨1,1,![(16 / 25), (9 / 25), (0 / 1)],xyz,(8867 / 25000),(35287 / 390625),(3061 / 12500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked406 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow406.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked407 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow407.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked408 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow408.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked409 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow409.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked410 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow410.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨1,2,![(16 / 25), (19 / 50), (19 / 2500)],xyz,(893313 / 2500000),(32368 / 390625),(7543117 / 31250000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked411 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow411.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked412 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow412.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked413 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow413.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked414 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow414.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked415 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow415.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨1,3,![(16 / 25), (19 / 50), (19 / 50)],xyz,(193 / 500),(32368 / 390625),(43667 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked416 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow416.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked417 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow417.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked418 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow418.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked419 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow419.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked420 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow420.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨1,4,![(21 / 25), (2 / 25), (2 / 25)],xyz,(73 / 200),(89383 / 390625),(69351 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked421 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow421.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked422 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow422.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked423 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow423.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked424 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow424.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked425 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow425.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨1,5,![(21 / 25), (4 / 25), (0 / 1)],xyz,(9177 / 25000),(71407 / 390625),(3291 / 12500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked426 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow426.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked427 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow427.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked428 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow428.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked429 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow429.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked430 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow430.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨1,6,![(21 / 25), (19 / 50), (209 / 2500)],xyz,(990443 / 2500000),(32368 / 390625),(7024287 / 31250000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked431 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow431.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked432 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow432.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked433 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow433.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked434 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow434.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked435 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow435.row = true := by
  decide +kernel
def params7 : FloorParameters :=
  ⟨1,7,![(21 / 25), (19 / 50), (19 / 50)],xyz,(419 / 1000),(32368 / 390625),(55167 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked436 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow436.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked437 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow437.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked438 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow438.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked439 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow439.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked440 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow440.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001
