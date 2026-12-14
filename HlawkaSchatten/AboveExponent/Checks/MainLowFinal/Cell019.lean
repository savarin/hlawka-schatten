module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch007
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(150193 / 500000), (18457 / 40000), (98059 / 200000)]
def params0 : LowParameters :=
  ⟨19, 0, .whole, ![(13 / 20), (23 / 100), (23 / 50)], theta, ![(64477 / 125000), (12041 / 25000), (114127 / 250000), (0 / 1), (0 / 1), (6043 / 1000000), (73957 / 500000), (81161 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked325 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked326 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨19, 1, .whole, ![(13 / 20), (23 / 100), (363 / 380)], theta, ![(125051 / 250000), (111077 / 200000), (88727 / 200000), (0 / 1), (0 / 1), (6177 / 250000), (18923 / 125000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked327 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked328 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨19, 2, .whole, ![(13 / 20), (247 / 1000), (1 / 1)], theta, ![(564893 / 1000000), (142731 / 250000), (508371 / 1000000), (0 / 1), (0 / 1), (57311 / 1000000), (88433 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked329 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked330 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨19, 3, .whole, ![(13 / 20), (13 / 25), (23 / 50)], theta, ![(254967 / 500000), (551191 / 1000000), (217737 / 500000), (0 / 1), (0 / 1), (8467 / 250000), (6929 / 200000), (40181 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked331 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked332 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨19, 4, .whole, ![(13 / 20), (13 / 25), (1 / 1)], theta, ![(525781 / 1000000), (56039 / 100000), (446359 / 1000000), (0 / 1), (0 / 1), (44543 / 1000000), (55129 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked333 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked334 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨19, 5, .whole, ![(1 / 1), (23 / 100), (23 / 50)], theta, ![(506297 / 1000000), (554911 / 1000000), (254163 / 500000), (0 / 1), (0 / 1), (0 / 1), (152843 / 1000000), (5931 / 100000), (32999 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked335 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked336 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨19, 6, .whole, ![(1 / 1), (23 / 100), (23 / 38)], theta, ![(450463 / 1000000), (254781 / 500000), (383619 / 1000000), (0 / 1), (0 / 1), (0 / 1), (121713 / 1000000), (38713 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked337 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked338 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨19, 7, .whole, ![(1 / 1), (19 / 50), (1 / 1)], theta, ![(492387 / 1000000), (298437 / 500000), (408317 / 1000000), (0 / 1), (0 / 1), (0 / 1), (40897 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked339 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked340 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨19, 8, .whole, ![(1 / 1), (13 / 25), (23 / 50)], theta, ![(480599 / 1000000), (538719 / 1000000), (6478 / 15625), (0 / 1), (0 / 1), (0 / 1), (59 / 8000), (25287 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked341 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked342 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨19, 9, .whole, ![(1 / 1), (13 / 25), (1 / 1)], theta, ![(524329 / 1000000), (294913 / 500000), (208177 / 500000), (0 / 1), (0 / 1), (0 / 1), (17519 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked343 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked344 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
