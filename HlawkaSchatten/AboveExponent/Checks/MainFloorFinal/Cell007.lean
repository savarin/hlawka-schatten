module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch013
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch014
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(1149 / 3125), (1971 / 5000), (14057 / 25000)]
def params0 : FloorParameters :=
  ⟨7,0,![(21 / 25), (18 / 25), (133 / 625)],xyz,(68929 / 156250),(2023 / 390625),(1397461 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked641 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow641.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked642 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow642.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked643 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow643.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked644 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow644.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked645 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow645.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨7,1,![(21 / 25), (18 / 25), (19 / 50)],xyz,(22701 / 50000),(2023 / 390625),(17587 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked646 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow646.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked647 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow647.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked648 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow648.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked649 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow649.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked650 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow650.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨7,2,![(21 / 25), (21 / 25), (323 / 1250)],xyz,(571271 / 1250000),(7 / 390625),(1301701 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked651 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow651.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked652 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow652.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked653 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow653.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked654 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow654.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked655 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow655.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨7,3,![(21 / 25), (21 / 25), (19 / 50)],xyz,(23319 / 50000),(7 / 390625),(37853 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked656 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow656.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked657 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow657.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked658 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow658.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked659 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow659.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked660 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow660.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨7,4,![(1 / 1), (18 / 25), (171 / 625)],xyz,(147571 / 312500),(2023 / 390625),(1324057 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked661 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow661.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked662 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow662.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked663 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow663.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked664 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow664.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked665 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow665.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨7,5,![(1 / 1), (18 / 25), (19 / 50)],xyz,(24021 / 50000),(2023 / 390625),(19887 / 156250)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked666 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow666.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked667 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow667.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked668 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow668.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked669 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow669.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked670 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow670.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨7,6,![(1 / 1), (1 / 1), (19 / 50)],xyz,(25463 / 50000),(7 / 625),(1841 / 12500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked671 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow671.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked672 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow672.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked673 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow673.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked674 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow674.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked675 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow675.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell007
