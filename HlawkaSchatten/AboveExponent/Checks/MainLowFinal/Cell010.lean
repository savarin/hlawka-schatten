module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch004
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(113403 / 1000000), (3953 / 12500), (80921 / 125000)]
def params0 : LowParameters :=
  ⟨10, 0, .high, ![(3 / 5), (6 / 25), (4 / 25)], theta, ![(1781 / 8000), (13399 / 40000), (0 / 1), (43829 / 500000), (0 / 1), (0 / 1), (0 / 1), (8377 / 250000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked173 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked174 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨10, 1, .high, ![(3 / 5), (6 / 25), (23 / 50)], theta, ![(5431 / 25000), (363117 / 1000000), (0 / 1), (3317 / 31250), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked175 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked176 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨10, 2, .high, ![(3 / 5), (2 / 5), (0 / 1)], theta, ![(340267 / 1000000), (46947 / 125000), (0 / 1), (53907 / 250000), (0 / 1), (0 / 1), (0 / 1), (84697 / 1000000), (130111 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked177 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked178 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨10, 3, .high, ![(3 / 5), (43 / 100), (57 / 5000)], theta, ![(36979 / 100000), (46757 / 125000), (0 / 1), (46969 / 200000), (0 / 1), (0 / 1), (0 / 1), (94501 / 1000000), (131031 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked179 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked180 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨10, 4, .high, ![(3 / 5), (43 / 100), (23 / 50)], theta, ![(206797 / 500000), (178123 / 500000), (0 / 1), (107359 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked181 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked182 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨10, 5, .high, ![(19 / 25), (6 / 25), (0 / 1)], theta, ![(293167 / 1000000), (35321 / 100000), (0 / 1), (18141 / 100000), (0 / 1), (0 / 1), (29551 / 1000000), (33657 / 500000), (7683 / 62500)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked183 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked184 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨10, 6, .high, ![(1 / 1), (6 / 25), (57 / 625)], theta, ![(328671 / 1000000), (5622 / 15625), (0 / 1), (355627 / 1000000), (0 / 1), (0 / 1), (20269 / 500000), (64129 / 1000000), (39681 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked185 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked186 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨10, 7, .high, ![(1 / 1), (6 / 25), (23 / 50)], theta, ![(169671 / 500000), (403939 / 1000000), (0 / 1), (214619 / 1000000), (0 / 1), (0 / 1), (23073 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked187 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked188 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨10, 8, .high, ![(1 / 1), (43 / 100), (817 / 5000)], theta, ![(346579 / 1000000), (368651 / 1000000), (0 / 1), (14563 / 40000), (0 / 1), (0 / 1), (0 / 1), (58843 / 1000000), (2809 / 62500)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked189 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked190 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨10, 9, .high, ![(1 / 1), (43 / 100), (23 / 50)], theta, ![(416213 / 1000000), (215869 / 500000), (0 / 1), (177391 / 500000), (0 / 1), (0 / 1), (5649 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked191 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked192 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
