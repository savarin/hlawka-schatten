module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch004
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch005
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(5587 / 31250), (8159 / 31250), (695693 / 1000000)]
def params0 : LowParameters :=
  ⟨11, 0, .high, ![(3 / 5), (43 / 100), (57 / 5000)], theta, ![(367779 / 1000000), (93773 / 250000), (0 / 1), (198519 / 1000000), (0 / 1), (0 / 1), (0 / 1), (105669 / 1000000), (2781 / 25000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked193 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked194 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨11, 1, .high, ![(3 / 5), (43 / 100), (23 / 50)], theta, ![(376373 / 1000000), (302851 / 1000000), (0 / 1), (203799 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked195 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked196 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨11, 2, .high, ![(3 / 5), (3 / 5), (19 / 250)], theta, ![(350247 / 1000000), (171423 / 500000), (0 / 1), (233913 / 1000000), (0 / 1), (0 / 1), (0 / 1), (2377 / 31250), (93237 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked197 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked198 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨11, 3, .high, ![(3 / 5), (3 / 5), (23 / 50)], theta, ![(318129 / 1000000), (366839 / 1000000), (0 / 1), (220849 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked199 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked200 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨11, 4, .high, ![(63 / 100), (63 / 100), (247 / 2500)], theta, ![(372181 / 1000000), (5681 / 15625), (0 / 1), (63073 / 250000), (0 / 1), (0 / 1), (0 / 1), (20269 / 250000), (42153 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked201 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked202 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨11, 5, .high, ![(63 / 100), (63 / 100), (23 / 50)], theta, ![(11773 / 31250), (47443 / 125000), (0 / 1), (99161 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked203 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked204 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨11, 6, .high, ![(1 / 1), (43 / 100), (817 / 5000)], theta, ![(18141 / 50000), (43533 / 125000), (0 / 1), (299003 / 1000000), (0 / 1), (0 / 1), (0 / 1), (85973 / 1000000), (16151 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked205 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked206 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨11, 7, .high, ![(1 / 1), (43 / 100), (23 / 50)], theta, ![(41761 / 100000), (408403 / 1000000), (0 / 1), (64429 / 200000), (0 / 1), (0 / 1), (24089 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked207 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked208 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨11, 8, .high, ![(1 / 1), (63 / 100), (1197 / 5000)], theta, ![(45399 / 125000), (175109 / 500000), (0 / 1), (163873 / 500000), (0 / 1), (0 / 1), (0 / 1), (27501 / 500000), (9 / 625)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked209 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked210 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨11, 9, .high, ![(1 / 1), (63 / 100), (23 / 50)], theta, ![(54053 / 125000), (391783 / 1000000), (0 / 1), (2727 / 8000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked211 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked212 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
