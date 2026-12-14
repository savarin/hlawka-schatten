module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch003
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(240383 / 1000000), (133987 / 500000), (503033 / 1000000)]
def params0 : LowParameters :=
  ⟨8, 0, .high, ![(27 / 100), (27 / 100), (23 / 50)], theta, ![(14559 / 50000), (61263 / 250000), (0 / 1), (125267 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked133 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked134 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨8, 1, .high, ![(1 / 2), (1 / 2), (0 / 1)], theta, ![(9199 / 25000), (186301 / 500000), (0 / 1), (258001 / 1000000), (0 / 1), (0 / 1), (0 / 1), (70063 / 1000000), (1463 / 8000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked135 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked136 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨8, 2, .high, ![(27 / 50), (0 / 1), (23 / 50)], theta, ![(3321 / 12500), (384883 / 1000000), (0 / 1), (35257 / 125000), (0 / 1), (0 / 1), (143039 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked137 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked138 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨8, 3, .high, ![(3 / 5), (0 / 1), (2 / 5)], theta, ![(41551 / 125000), (431901 / 1000000), (0 / 1), (173461 / 500000), (0 / 1), (0 / 1), (90299 / 500000), (0 / 1), (8777 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked139 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked140 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨8, 4, .high, ![(3 / 5), (57 / 2500), (23 / 50)], theta, ![(160043 / 500000), (733 / 2000), (0 / 1), (288979 / 1000000), (0 / 1), (0 / 1), (14709 / 100000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked141 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked142 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨8, 5, .high, ![(3 / 5), (2 / 5), (0 / 1)], theta, ![(80189 / 200000), (213291 / 500000), (0 / 1), (175251 / 500000), (0 / 1), (0 / 1), (641 / 40000), (1288 / 15625), (7791 / 40000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked143 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked144 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨8, 6, .high, ![(3 / 5), (3 / 5), (19 / 250)], theta, ![(432113 / 1000000), (90797 / 200000), (0 / 1), (190169 / 500000), (0 / 1), (0 / 1), (0 / 1), (28987 / 500000), (196723 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked145 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked146 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨8, 7, .high, ![(3 / 5), (3 / 5), (23 / 50)], theta, ![(43137 / 125000), (19279 / 62500), (0 / 1), (318031 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked147 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked148 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
