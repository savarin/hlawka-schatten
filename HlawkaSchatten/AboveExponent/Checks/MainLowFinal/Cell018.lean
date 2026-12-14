module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch007
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(27633 / 125000), (97549 / 200000), (388803 / 1000000)]
def params0 : LowParameters :=
  ⟨18, 0, .whole, ![(13 / 20), (209 / 5000), (23 / 50)], theta, ![(191029 / 500000), (28517 / 62500), (370017 / 1000000), (0 / 1), (0 / 1), (0 / 1), (43893 / 250000), (4169 / 1000000), (5361 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked313 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked314 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨18, 1, .whole, ![(13 / 20), (23 / 100), (23 / 50)], theta, ![(166623 / 500000), (459907 / 1000000), (95281 / 250000), (0 / 1), (0 / 1), (0 / 1), (19571 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked315 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked316 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨18, 2, .whole, ![(13 / 20), (23 / 100), (363 / 380)], theta, ![(233101 / 500000), (262403 / 500000), (104119 / 250000), (0 / 1), (0 / 1), (0 / 1), (29633 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked317 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked318 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨18, 3, .whole, ![(1 / 1), (437 / 2500), (23 / 50)], theta, ![(53379 / 125000), (105761 / 200000), (400133 / 1000000), (0 / 1), (0 / 1), (0 / 1), (127751 / 1000000), (2827 / 1000000), (4753 / 100000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked319 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked320 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨18, 4, .whole, ![(1 / 1), (23 / 100), (23 / 50)], theta, ![(99773 / 250000), (66241 / 125000), (185533 / 500000), (0 / 1), (0 / 1), (0 / 1), (42589 / 500000), (57 / 50000), (29321 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked321 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked322 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨18, 5, .whole, ![(1 / 1), (23 / 100), (23 / 38)], theta, ![(374347 / 1000000), (526671 / 1000000), (164283 / 500000), (0 / 1), (0 / 1), (0 / 1), (18671 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked323 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked324 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
