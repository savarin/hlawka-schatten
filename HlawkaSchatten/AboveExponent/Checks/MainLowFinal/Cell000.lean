module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch001
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(228371 / 1000000), (58861 / 200000), (419189 / 1000000)]
def params0 : LowParameters :=
  ⟨0, 0, .low, ![(27 / 100), (27 / 100), (23 / 50)], theta, ![(158437 / 500000), (89127 / 250000), (171187 / 1000000), (36299 / 500000), (0 / 1), (0 / 1), (12091 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked1 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked2 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨0, 1, .low, ![(1 / 2), (1 / 2), (0 / 1)], theta, ![(413591 / 1000000), (8379 / 20000), (28383 / 100000), (161279 / 500000), (0 / 1), (0 / 1), (0 / 1), (108139 / 500000), (9319 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked3 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked4 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨0, 2, .low, ![(27 / 50), (0 / 1), (23 / 50)], theta, ![(43391 / 125000), (77477 / 200000), (170263 / 500000), (60047 / 250000), (0 / 1), (0 / 1), (9329 / 50000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked5 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked6 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨0, 3, .low, ![(16 / 25), (0 / 1), (9 / 25)], theta, ![(403919 / 1000000), (6653 / 15625), (213801 / 500000), (359941 / 1000000), (0 / 1), (0 / 1), (28423 / 125000), (734 / 15625), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked7 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked8 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨0, 4, .low, ![(16 / 25), (19 / 500), (23 / 50)], theta, ![(352727 / 1000000), (25273 / 62500), (893 / 2500), (134569 / 500000), (0 / 1), (0 / 1), (8537 / 50000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked9 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked10 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨0, 5, .low, ![(16 / 25), (9 / 25), (0 / 1)], theta, ![(77401 / 200000), (49711 / 125000), (318639 / 1000000), (98483 / 250000), (0 / 1), (0 / 1), (37111 / 1000000), (37057 / 200000), (2889 / 100000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked11 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked12 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨0, 6, .low, ![(16 / 25), (16 / 25), (133 / 1250)], theta, ![(101203 / 250000), (396161 / 1000000), (113143 / 250000), (430919 / 1000000), (0 / 1), (0 / 1), (0 / 1), (5683 / 40000), (9313 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked13 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked14 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨0, 7, .low, ![(16 / 25), (16 / 25), (23 / 50)], theta, ![(227739 / 500000), (469803 / 1000000), (21427 / 40000), (389617 / 1000000), (531 / 20000), (0 / 1), (0 / 1), (15531 / 1000000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked15 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked16 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
