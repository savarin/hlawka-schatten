module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch002
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(75879 / 250000), (4824 / 15625), (132373 / 250000)]
def params0 : LowParameters :=
  ⟨3, 0, .low, ![(16 / 25), (16 / 25), (133 / 1250)], theta, ![(92851 / 200000), (46573 / 100000), (381979 / 1000000), (387327 / 1000000), (0 / 1), (0 / 1), (0 / 1), (155651 / 1000000), (8839 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked53 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked54 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨3, 1, .low, ![(16 / 25), (16 / 25), (23 / 50)], theta, ![(9463 / 20000), (425441 / 1000000), (289543 / 1000000), (204423 / 1000000), (0 / 1), (0 / 1), (0 / 1), (19989 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked55 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked56 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨3, 2, .low, ![(21 / 25), (16 / 25), (114 / 625)], theta, ![(50353 / 100000), (102209 / 200000), (463989 / 1000000), (119317 / 250000), (0 / 1), (0 / 1), (0 / 1), (22451 / 125000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked57 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked58 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨3, 3, .low, ![(21 / 25), (16 / 25), (23 / 50)], theta, ![(474123 / 1000000), (472843 / 1000000), (408081 / 1000000), (292317 / 1000000), (0 / 1), (0 / 1), (0 / 1), (35667 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked59 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked60 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨3, 4, .low, ![(21 / 25), (21 / 25), (323 / 1250)], theta, ![(211 / 400), (531267 / 1000000), (527417 / 1000000), (219011 / 500000), (0 / 1), (0 / 1), (0 / 1), (149 / 1000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked61 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked62 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨3, 5, .low, ![(21 / 25), (21 / 25), (23 / 50)], theta, ![(535823 / 1000000), (534769 / 1000000), (514407 / 1000000), (47617 / 125000), (0 / 1), (0 / 1), (0 / 1), (37159 / 500000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked63 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked64 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
