module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch002
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch003
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(28821 / 125000), (74739 / 200000), (119267 / 200000)]
def params0 : LowParameters :=
  ⟨6, 0, .low, ![(21 / 25), (12 / 25), (76 / 625)], theta, ![(472207 / 1000000), (232069 / 500000), (383143 / 1000000), (184931 / 500000), (0 / 1), (0 / 1), (36649 / 1000000), (43053 / 250000), (17927 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked101 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked102 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨6, 1, .low, ![(21 / 25), (12 / 25), (23 / 50)], theta, ![(189911 / 500000), (436599 / 1000000), (17049 / 50000), (80863 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked103 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked104 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨6, 2, .low, ![(21 / 25), (18 / 25), (133 / 625)], theta, ![(20969 / 40000), (473323 / 1000000), (40893 / 100000), (179697 / 500000), (0 / 1), (0 / 1), (0 / 1), (77043 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked105 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked106 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨6, 3, .low, ![(21 / 25), (18 / 25), (23 / 50)], theta, ![(548113 / 1000000), (33183 / 62500), (439573 / 1000000), (262117 / 1000000), (0 / 1), (0 / 1), (0 / 1), (18191 / 250000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked107 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked108 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨6, 4, .low, ![(1 / 1), (12 / 25), (114 / 625)], theta, ![(440041 / 1000000), (408883 / 1000000), (85263 / 200000), (384303 / 1000000), (0 / 1), (0 / 1), (20521 / 1000000), (131267 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked109 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked110 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨6, 5, .low, ![(1 / 1), (12 / 25), (23 / 50)], theta, ![(230251 / 500000), (444589 / 1000000), (105243 / 250000), (201813 / 1000000), (0 / 1), (0 / 1), (14143 / 1000000), (14553 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked111 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked112 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨6, 6, .low, ![(1 / 1), (18 / 25), (171 / 625)], theta, ![(514399 / 1000000), (461567 / 1000000), (461097 / 1000000), (180249 / 500000), (0 / 1), (0 / 1), (0 / 1), (15191 / 125000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked113 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked114 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨6, 7, .low, ![(1 / 1), (18 / 25), (23 / 50)], theta, ![(562893 / 1000000), (270617 / 500000), (56643 / 125000), (71971 / 250000), (0 / 1), (0 / 1), (0 / 1), (35793 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked115 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked116 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
