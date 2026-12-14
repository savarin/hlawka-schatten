module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch007
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch008
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(180411 / 500000), (197537 / 500000), (273291 / 500000)]
def params0 : LowParameters :=
  ⟨20, 0, .whole, ![(13 / 20), (13 / 25), (23 / 50)], theta, ![(614991 / 1000000), (68289 / 125000), (479777 / 1000000), (0 / 1), (0 / 1), (10659 / 500000), (25259 / 250000), (4269 / 40000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked345 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked346 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨20, 1, .whole, ![(13 / 20), (13 / 25), (1 / 1)], theta, ![(645431 / 1000000), (620737 / 1000000), (134631 / 250000), (0 / 1), (0 / 1), (85671 / 1000000), (31133 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked347 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked348 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨20, 2, .whole, ![(13 / 20), (13 / 20), (23 / 50)], theta, ![(109287 / 200000), (10657 / 20000), (183841 / 500000), (0 / 1), (0 / 1), (22951 / 1000000), (18417 / 1000000), (70399 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked349 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked350 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨20, 3, .whole, ![(13 / 20), (13 / 20), (1 / 1)], theta, ![(75779 / 125000), (593231 / 1000000), (239087 / 500000), (0 / 1), (0 / 1), (11553 / 200000), (8957 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked351 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked352 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨20, 4, .whole, ![(1 / 1), (13 / 25), (23 / 50)], theta, ![(114607 / 200000), (69943 / 125000), (427729 / 1000000), (0 / 1), (0 / 1), (0 / 1), (28539 / 500000), (21393 / 200000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked353 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked354 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨20, 5, .whole, ![(1 / 1), (13 / 25), (1 / 1)], theta, ![(588773 / 1000000), (307847 / 500000), (120071 / 250000), (0 / 1), (0 / 1), (0 / 1), (46097 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked355 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked356 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨20, 6, .whole, ![(1 / 1), (1 / 1), (23 / 50)], theta, ![(661401 / 1000000), (320449 / 500000), (597921 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (105963 / 1000000), (45949 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked357 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked358 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨20, 7, .whole, ![(1 / 1), (1 / 1), (1 / 1)], theta, ![(42419 / 62500), (605249 / 1000000), (503157 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked359 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked360 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
