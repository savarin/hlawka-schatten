module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch002
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(6549 / 40000), (205507 / 500000), (136163 / 250000)]
def params0 : LowParameters :=
  ⟨5, 0, .low, ![(21 / 25), (6 / 25), (19 / 625)], theta, ![(445379 / 1000000), (454239 / 1000000), (390439 / 1000000), (76871 / 200000), (0 / 1), (0 / 1), (47831 / 500000), (166497 / 1000000), (74983 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked85 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked86 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨5, 1, .low, ![(21 / 25), (6 / 25), (23 / 50)], theta, ![(167243 / 500000), (472317 / 1000000), (69267 / 250000), (72073 / 500000), (0 / 1), (0 / 1), (46907 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked87 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked88 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨5, 2, .low, ![(21 / 25), (12 / 25), (76 / 625)], theta, ![(242613 / 500000), (446689 / 1000000), (85269 / 200000), (414923 / 1000000), (0 / 1), (0 / 1), (24877 / 1000000), (158837 / 1000000), (35307 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked89 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked90 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨5, 3, .low, ![(21 / 25), (12 / 25), (23 / 50)], theta, ![(406309 / 1000000), (480403 / 1000000), (371403 / 1000000), (104459 / 500000), (0 / 1), (0 / 1), (0 / 1), (877 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked91 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked92 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨5, 4, .low, ![(1 / 1), (6 / 25), (57 / 625)], theta, ![(471899 / 1000000), (440591 / 1000000), (115853 / 250000), (35479 / 100000), (0 / 1), (0 / 1), (108459 / 1000000), (80541 / 500000), (49219 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked93 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked94 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨5, 5, .low, ![(1 / 1), (6 / 25), (23 / 50)], theta, ![(13509 / 31250), (445613 / 1000000), (179173 / 500000), (118243 / 500000), (0 / 1), (0 / 1), (22553 / 250000), (1293 / 125000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked95 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked96 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨5, 6, .low, ![(1 / 1), (12 / 25), (114 / 625)], theta, ![(480899 / 1000000), (54761 / 125000), (213013 / 500000), (442673 / 1000000), (0 / 1), (0 / 1), (1191 / 50000), (14483 / 100000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked97 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked98 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨5, 7, .low, ![(1 / 1), (12 / 25), (23 / 50)], theta, ![(477253 / 1000000), (500069 / 1000000), (248883 / 500000), (55823 / 200000), (0 / 1), (0 / 1), (12819 / 500000), (30563 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked99 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked100 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
