module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch005
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(138843 / 500000), (70051 / 250000), (338403 / 500000)]
def params0 : LowParameters :=
  ⟨12, 0, .high, ![(63 / 100), (63 / 100), (247 / 2500)], theta, ![(428679 / 1000000), (43199 / 100000), (0 / 1), (49073 / 200000), (0 / 1), (0 / 1), (0 / 1), (54891 / 500000), (18661 / 200000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked213 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked214 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨12, 1, .high, ![(63 / 100), (63 / 100), (23 / 50)], theta, ![(171379 / 500000), (107083 / 250000), (0 / 1), (14863 / 100000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked215 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked216 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨12, 2, .high, ![(1 / 1), (63 / 100), (1197 / 5000)], theta, ![(528727 / 1000000), (265479 / 500000), (0 / 1), (170113 / 500000), (0 / 1), (0 / 1), (0 / 1), (2709 / 20000), (16363 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked217 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked218 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨12, 3, .high, ![(1 / 1), (63 / 100), (23 / 50)], theta, ![(115573 / 250000), (348321 / 1000000), (0 / 1), (81303 / 250000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked219 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked220 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨12, 4, .high, ![(1 / 1), (1 / 1), (19 / 50)], theta, ![(255687 / 500000), (484831 / 1000000), (0 / 1), (13193 / 40000), (0 / 1), (0 / 1), (0 / 1), (20587 / 250000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked221 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked222 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨12, 5, .high, ![(1 / 1), (1 / 1), (23 / 50)], theta, ![(454311 / 1000000), (167 / 400), (0 / 1), (88393 / 250000), (0 / 1), (0 / 1), (0 / 1), (21067 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked223 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked224 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
