module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch006
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch007
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(356657 / 1000000), (388597 / 1000000), (82549 / 200000)]
def params0 : LowParameters :=
  ⟨17, 0, .whole, ![(2 / 5), (8 / 25), (23 / 50)], theta, ![(446261 / 1000000), (223473 / 500000), (356767 / 1000000), (0 / 1), (0 / 1), (40481 / 1000000), (3021 / 50000), (47443 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked297 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked298 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨17, 1, .whole, ![(2 / 5), (8 / 25), (1 / 1)], theta, ![(136453 / 250000), (265323 / 500000), (519091 / 1000000), (0 / 1), (0 / 1), (110077 / 1000000), (437 / 3125), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked299 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked300 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨17, 2, .whole, ![(2 / 5), (2 / 5), (23 / 50)], theta, ![(91783 / 200000), (444083 / 1000000), (36519 / 100000), (0 / 1), (0 / 1), (27751 / 500000), (3599 / 125000), (53471 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked301 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked302 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨17, 3, .whole, ![(2 / 5), (2 / 5), (1 / 1)], theta, ![(493781 / 1000000), (488973 / 1000000), (93731 / 200000), (0 / 1), (0 / 1), (87613 / 1000000), (141 / 1600), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked303 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked304 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨17, 4, .whole, ![(13 / 20), (8 / 25), (23 / 50)], theta, ![(452667 / 1000000), (488769 / 1000000), (448289 / 1000000), (0 / 1), (0 / 1), (0 / 1), (47039 / 500000), (18499 / 1000000), (9451 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked305 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked306 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨17, 5, .whole, ![(13 / 20), (8 / 25), (1 / 1)], theta, ![(508099 / 1000000), (127767 / 250000), (98529 / 200000), (0 / 1), (0 / 1), (8301 / 1000000), (61707 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked307 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked308 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨17, 6, .whole, ![(13 / 20), (13 / 20), (23 / 50)], theta, ![(258083 / 500000), (25339 / 50000), (116163 / 250000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (1693 / 25000), (8103 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked309 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked310 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨17, 7, .whole, ![(13 / 20), (13 / 20), (1 / 1)], theta, ![(589563 / 1000000), (575403 / 1000000), (51309 / 100000), (0 / 1), (6361 / 250000), (491 / 12500), (38081 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked311 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked312 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
