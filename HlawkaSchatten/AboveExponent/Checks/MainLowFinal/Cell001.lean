module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch001
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(30093 / 200000), (372833 / 1000000), (54417 / 125000)]
def params0 : LowParameters :=
  ⟨1, 0, .low, ![(16 / 25), (0 / 1), (9 / 25)], theta, ![(60241 / 250000), (49521 / 125000), (48089 / 200000), (161837 / 1000000), (0 / 1), (0 / 1), (32561 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked17 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked18 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨1, 1, .low, ![(16 / 25), (19 / 500), (23 / 50)], theta, ![(9907 / 40000), (20659 / 50000), (182909 / 500000), (130343 / 1000000), (0 / 1), (0 / 1), (1339 / 12500), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked19 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked20 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨1, 2, .low, ![(16 / 25), (9 / 25), (0 / 1)], theta, ![(332997 / 1000000), (207487 / 500000), (148047 / 500000), (367667 / 1000000), (0 / 1), (0 / 1), (15409 / 1000000), (39659 / 200000), (29083 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked21 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked22 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨1, 3, .low, ![(16 / 25), (19 / 50), (19 / 2500)], theta, ![(18409 / 50000), (97851 / 250000), (16591 / 62500), (39167 / 125000), (0 / 1), (0 / 1), (0 / 1), (91123 / 500000), (8991 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked23 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked24 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨1, 4, .low, ![(16 / 25), (19 / 50), (23 / 50)], theta, ![(168071 / 500000), (92737 / 200000), (16629 / 62500), (92213 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked25 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked26 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨1, 5, .low, ![(21 / 25), (0 / 1), (4 / 25)], theta, ![(43539 / 125000), (49503 / 125000), (374317 / 1000000), (373289 / 1000000), (0 / 1), (0 / 1), (50653 / 250000), (2727 / 31250), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked27 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked28 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨1, 6, .low, ![(21 / 25), (57 / 500), (23 / 50)], theta, ![(380329 / 1000000), (454479 / 1000000), (451547 / 1000000), (69379 / 250000), (0 / 1), (0 / 1), (34153 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked29 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked30 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨1, 7, .low, ![(21 / 25), (4 / 25), (0 / 1)], theta, ![(49321 / 125000), (419091 / 1000000), (4527 / 10000), (84851 / 250000), (0 / 1), (0 / 1), (55487 / 500000), (150417 / 1000000), (21611 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked31 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked32 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨1, 8, .low, ![(21 / 25), (19 / 50), (209 / 2500)], theta, ![(415853 / 1000000), (80607 / 200000), (476091 / 1000000), (117 / 250), (0 / 1), (0 / 1), (7603 / 250000), (23541 / 200000), (35721 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked33 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked34 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨1, 9, .low, ![(21 / 25), (19 / 50), (23 / 50)], theta, ![(108579 / 250000), (24211 / 50000), (44211 / 100000), (138543 / 250000), (0 / 1), (0 / 1), (1431 / 31250), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked35 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked36 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
