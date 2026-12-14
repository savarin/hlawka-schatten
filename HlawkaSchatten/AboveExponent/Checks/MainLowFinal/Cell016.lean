module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch006
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(87797 / 250000), (451509 / 1000000), (287703 / 1000000)]
def params0 : LowParameters :=
  ⟨16, 0, .whole, ![(2 / 5), (57 / 1250), (18 / 25)], theta, ![(419583 / 1000000), (46657 / 100000), (423383 / 1000000), (0 / 1), (0 / 1), (19601 / 500000), (197953 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked281 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked282 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨16, 1, .whole, ![(2 / 5), (19 / 125), (1 / 1)], theta, ![(1099 / 2500), (463041 / 1000000), (103317 / 250000), (0 / 1), (0 / 1), (19113 / 500000), (38603 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked283 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked284 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨16, 2, .whole, ![(2 / 5), (8 / 25), (18 / 25)], theta, ![(199209 / 500000), (196713 / 500000), (88789 / 250000), (0 / 1), (0 / 1), (51553 / 1000000), (52601 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked285 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked286 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨16, 3, .whole, ![(2 / 5), (8 / 25), (1 / 1)], theta, ![(79101 / 200000), (49883 / 100000), (203459 / 500000), (0 / 1), (0 / 1), (37661 / 1000000), (6999 / 100000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked287 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked288 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨16, 4, .whole, ![(13 / 20), (703 / 5000), (18 / 25)], theta, ![(49121 / 125000), (45757 / 100000), (202979 / 500000), (0 / 1), (0 / 1), (0 / 1), (134103 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked289 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked290 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨16, 5, .whole, ![(13 / 20), (247 / 1000), (1 / 1)], theta, ![(64147 / 125000), (56291 / 100000), (268243 / 500000), (0 / 1), (0 / 1), (0 / 1), (7477 / 50000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked291 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked292 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨16, 6, .whole, ![(13 / 20), (8 / 25), (18 / 25)], theta, ![(408361 / 1000000), (548431 / 1000000), (6659 / 15625), (0 / 1), (0 / 1), (0 / 1), (28597 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked293 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked294 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨16, 7, .whole, ![(13 / 20), (8 / 25), (1 / 1)], theta, ![(507603 / 1000000), (580379 / 1000000), (5247 / 10000), (0 / 1), (37609 / 1000000), (0 / 1), (59239 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked295 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked296 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
