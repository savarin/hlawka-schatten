module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch010
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch011
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(8601 / 25000), (8601 / 25000), (5009 / 10000)]
def params0 : FloorParameters :=
  ⟨3,0,![(16 / 25), (16 / 25), (133 / 1250)],xyz,(489641 / 1250000),(5887 / 390625),(392729 / 1953125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked481 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow481.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked482 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow482.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked483 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow483.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked484 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow484.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked485 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow485.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨3,1,![(16 / 25), (16 / 25), (19 / 50)],xyz,(20639 / 50000),(5887 / 390625),(13819 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked486 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow486.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked487 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow487.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked488 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow488.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked489 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow489.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked490 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow490.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨3,2,![(21 / 25), (16 / 25), (114 / 625)],xyz,(269103 / 625000),(5887 / 390625),(1470231 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked491 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow491.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked492 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow492.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked493 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow493.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked494 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow494.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked495 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow495.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨3,3,![(21 / 25), (16 / 25), (19 / 50)],xyz,(22289 / 50000),(5887 / 390625),(8347 / 78125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked496 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow496.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked497 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow497.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked498 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow498.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked499 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow499.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked500 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow500.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨3,4,![(21 / 25), (21 / 25), (323 / 1250)],xyz,(571271 / 1250000),(7 / 390625),(1301701 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked501 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow501.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked502 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow502.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked503 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow503.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked504 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow504.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked505 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow505.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨3,5,![(21 / 25), (21 / 25), (19 / 50)],xyz,(23319 / 50000),(7 / 390625),(37853 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked506 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow506.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked507 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow507.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked508 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow508.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked509 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow509.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked510 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow510.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell003
