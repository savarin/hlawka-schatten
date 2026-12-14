module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch003
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(333953 / 1000000), (101473 / 250000), (999681 / 1000000)]
def params0 : LowParameters :=
  ⟨7, 0, .low, ![(21 / 25), (18 / 25), (133 / 625)], theta, ![(518149 / 1000000), (510959 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (2749 / 15625), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked117 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked118 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨7, 1, .low, ![(21 / 25), (18 / 25), (23 / 50)], theta, ![(530859 / 1000000), (410527 / 1000000), (3117 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (70399 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked119 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked120 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨7, 2, .low, ![(21 / 25), (21 / 25), (323 / 1250)], theta, ![(231351 / 500000), (229829 / 500000), (977 / 100000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (121893 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked121 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked122 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨7, 3, .low, ![(21 / 25), (21 / 25), (23 / 50)], theta, ![(80343 / 200000), (240483 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (1599 / 100000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked123 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked124 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨7, 4, .low, ![(1 / 1), (18 / 25), (171 / 625)], theta, ![(55743 / 125000), (99291 / 250000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (113483 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked125 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked126 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨7, 5, .low, ![(1 / 1), (18 / 25), (23 / 50)], theta, ![(400621 / 1000000), (448589 / 1000000), (1969 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (18081 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked127 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked128 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨7, 6, .low, ![(1 / 1), (1 / 1), (19 / 50)], theta, ![(461367 / 1000000), (98221 / 250000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (53109 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked129 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked130 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨7, 7, .low, ![(1 / 1), (1 / 1), (23 / 50)], theta, ![(92667 / 250000), (472567 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (1061 / 62500), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked131 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked132 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
