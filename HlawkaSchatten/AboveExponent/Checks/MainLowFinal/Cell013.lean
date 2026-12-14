module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch005
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(153171 / 500000), (21493 / 62500), (228981 / 1000000)]
def params0 : LowParameters :=
  ⟨13, 0, .whole, ![(7 / 50), (7 / 50), (18 / 25)], theta, ![(292927 / 1000000), (273627 / 1000000), (138243 / 500000), (0 / 1), (0 / 1), (88641 / 1000000), (73547 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked225 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked226 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨13, 1, .whole, ![(27 / 100), (27 / 100), (23 / 50)], theta, ![(13739 / 40000), (223059 / 1000000), (11749 / 40000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked227 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked228 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨13, 2, .whole, ![(7 / 25), (0 / 1), (18 / 25)], theta, ![(203743 / 500000), (24739 / 62500), (367557 / 1000000), (0 / 1), (0 / 1), (5829 / 125000), (54303 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked229 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked230 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨13, 3, .whole, ![(2 / 5), (0 / 1), (3 / 5)], theta, ![(105073 / 250000), (438063 / 1000000), (301049 / 1000000), (0 / 1), (0 / 1), (0 / 1), (152031 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked231 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked232 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨13, 4, .whole, ![(2 / 5), (57 / 1250), (18 / 25)], theta, ![(372633 / 1000000), (201039 / 500000), (304601 / 1000000), (0 / 1), (0 / 1), (0 / 1), (81063 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked233 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked234 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨13, 5, .whole, ![(2 / 5), (7 / 50), (23 / 50)], theta, ![(174687 / 500000), (59791 / 200000), (117409 / 500000), (0 / 1), (0 / 1), (0 / 1), (22603 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked235 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked236 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨13, 6, .whole, ![(2 / 5), (2 / 5), (23 / 50)], theta, ![(182159 / 500000), (410793 / 1000000), (336571 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (32601 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked237 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked238 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨13, 7, .whole, ![(2 / 5), (2 / 5), (18 / 25)], theta, ![(404431 / 1000000), (213127 / 500000), (44551 / 125000), (0 / 1), (0 / 1), (7053 / 500000), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked239 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked240 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
