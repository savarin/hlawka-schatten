module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch002
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(18833 / 200000), (466651 / 1000000), (100901 / 200000)]
def params0 : LowParameters :=
  ⟨4, 0, .low, ![(21 / 25), (0 / 1), (4 / 25)], theta, ![(266253 / 1000000), (57591 / 125000), (143753 / 500000), (10701 / 40000), (0 / 1), (0 / 1), (77817 / 500000), (47763 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked65 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked66 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨4, 1, .low, ![(21 / 25), (57 / 500), (23 / 50)], theta, ![(81211 / 250000), (238937 / 500000), (312049 / 1000000), (171453 / 1000000), (0 / 1), (0 / 1), (97437 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked67 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked68 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨4, 2, .low, ![(21 / 25), (4 / 25), (0 / 1)], theta, ![(35379 / 100000), (28703 / 62500), (210217 / 500000), (266811 / 1000000), (0 / 1), (0 / 1), (84169 / 1000000), (133141 / 1000000), (78731 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked69 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked70 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨4, 3, .low, ![(21 / 25), (6 / 25), (19 / 625)], theta, ![(94723 / 200000), (57981 / 125000), (428777 / 1000000), (22959 / 62500), (0 / 1), (0 / 1), (1551 / 15625), (172983 / 1000000), (42021 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked71 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked72 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨4, 4, .low, ![(21 / 25), (6 / 25), (23 / 50)], theta, ![(164659 / 500000), (120217 / 250000), (26373 / 62500), (34059 / 200000), (0 / 1), (0 / 1), (40633 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked73 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked74 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨4, 5, .low, ![(1 / 1), (76 / 1725), (8 / 69)], theta, ![(375229 / 1000000), (463843 / 1000000), (345303 / 1000000), (358329 / 1000000), (0 / 1), (0 / 1), (180889 / 1000000), (123469 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked75 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked76 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨4, 6, .low, ![(1 / 1), (8 / 69), (76 / 1725)], theta, ![(499991 / 1000000), (94859 / 200000), (249053 / 500000), (27489 / 62500), (0 / 1), (0 / 1), (193549 / 1000000), (203119 / 1000000), (54247 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked77 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked78 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨4, 7, .low, ![(1 / 1), (437 / 2500), (23 / 50)], theta, ![(395099 / 1000000), (252181 / 500000), (97531 / 200000), (224923 / 1000000), (0 / 1), (0 / 1), (24041 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked79 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked80 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨4, 8, .low, ![(1 / 1), (6 / 25), (57 / 625)], theta, ![(476451 / 1000000), (30063 / 62500), (501819 / 1000000), (72899 / 200000), (0 / 1), (0 / 1), (25141 / 250000), (148219 / 1000000), (3089 / 50000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked81 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked82 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨4, 9, .low, ![(1 / 1), (6 / 25), (23 / 50)], theta, ![(212517 / 500000), (101743 / 200000), (125739 / 250000), (245189 / 1000000), (0 / 1), (0 / 1), (77913 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked83 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked84 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
