module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch006
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(56993 / 250000), (94643 / 250000), (326133 / 1000000)]
def params0 : LowParameters :=
  ⟨15, 0, .whole, ![(2 / 5), (0 / 1), (3 / 5)], theta, ![(150721 / 500000), (407919 / 1000000), (83641 / 250000), (0 / 1), (0 / 1), (11783 / 500000), (21957 / 125000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked261 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked262 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨15, 1, .whole, ![(2 / 5), (57 / 1250), (18 / 25)], theta, ![(40279 / 100000), (242977 / 500000), (459369 / 1000000), (0 / 1), (0 / 1), (3329 / 50000), (214219 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked263 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked264 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨15, 2, .whole, ![(2 / 5), (7 / 50), (23 / 50)], theta, ![(11463 / 40000), (60459 / 200000), (198587 / 1000000), (0 / 1), (0 / 1), (0 / 1), (46121 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked265 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked266 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨15, 3, .whole, ![(2 / 5), (8 / 25), (23 / 50)], theta, ![(272057 / 1000000), (168151 / 500000), (28211 / 125000), (0 / 1), (0 / 1), (0 / 1), (2227 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked267 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked268 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨15, 4, .whole, ![(2 / 5), (8 / 25), (18 / 25)], theta, ![(8349 / 25000), (420403 / 1000000), (339597 / 1000000), (0 / 1), (0 / 1), (0 / 1), (17957 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked269 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked270 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨15, 5, .whole, ![(27 / 50), (0 / 1), (23 / 50)], theta, ![(349521 / 1000000), (82683 / 200000), (70197 / 200000), (0 / 1), (0 / 1), (0 / 1), (94939 / 500000), (0 / 1), (21551 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked271 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked272 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨15, 6, .whole, ![(13 / 20), (209 / 5000), (23 / 50)], theta, ![(69447 / 250000), (119337 / 250000), (327183 / 1000000), (0 / 1), (0 / 1), (0 / 1), (70159 / 500000), (0 / 1), (2281 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked273 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked274 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨15, 7, .whole, ![(13 / 20), (703 / 5000), (18 / 25)], theta, ![(211493 / 500000), (447583 / 1000000), (77879 / 200000), (0 / 1), (0 / 1), (0 / 1), (73183 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked275 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked276 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨15, 8, .whole, ![(13 / 20), (8 / 25), (23 / 50)], theta, ![(11413 / 31250), (100651 / 250000), (277303 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked277 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked278 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨15, 9, .whole, ![(13 / 20), (8 / 25), (18 / 25)], theta, ![(214177 / 500000), (240677 / 500000), (22661 / 50000), (0 / 1), (0 / 1), (0 / 1), (21259 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked279 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked280 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
