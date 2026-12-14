module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch008
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(906 / 3125), (906 / 3125), (2081 / 5000)]
def params0 : FloorParameters :=
  ⟨0,0,![(1 / 3), (1 / 3), (1 / 3)],xyz,(327 / 1000),(63 / 625),(271 / 4500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked361 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow361.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked362 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow362.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked363 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow363.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked364 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow364.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked365 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow365.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨0,1,![(19 / 50), (19 / 50), (19 / 50)],xyz,(3431 / 10000),(32368 / 390625),(28717 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked366 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow366.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked367 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow367.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked368 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow368.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked369 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow369.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked370 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow370.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨0,2,![(1 / 2), (1 / 2), (0 / 1)],xyz,(173 / 500),(28 / 625),(29 / 125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked371 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow371.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked372 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow372.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked373 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow373.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked374 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow374.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked375 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow375.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨0,3,![(16 / 25), (9 / 50), (9 / 50)],xyz,(7 / 20),(67228 / 390625),(97007 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked376 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow376.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked377 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow377.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked378 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow378.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked379 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow379.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked380 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow380.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨0,4,![(16 / 25), (9 / 25), (0 / 1)],xyz,(8867 / 25000),(35287 / 390625),(3061 / 12500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked381 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow381.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked382 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow382.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked383 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow383.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked384 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow384.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked385 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow385.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨0,5,![(16 / 25), (19 / 50), (19 / 50)],xyz,(193 / 500),(32368 / 390625),(43667 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked386 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow386.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked387 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow387.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked388 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow388.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked389 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow389.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked390 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow390.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨0,6,![(16 / 25), (16 / 25), (133 / 1250)],xyz,(489641 / 1250000),(5887 / 390625),(392729 / 1953125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked391 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow391.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked392 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow392.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked393 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow393.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked394 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow394.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked395 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow395.row = true := by
  decide +kernel
def params7 : FloorParameters :=
  ⟨0,7,![(16 / 25), (16 / 25), (19 / 50)],xyz,(20639 / 50000),(5887 / 390625),(13819 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked396 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow396.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked397 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow397.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked398 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow398.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked399 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow399.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked400 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow400.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell000
