module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch005
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch006
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(202799 / 500000), (428327 / 1000000), (186497 / 1000000)]
def params0 : LowParameters :=
  ⟨14, 0, .whole, ![(2 / 25), (2 / 25), (21 / 25)], theta, ![(42157 / 100000), (353833 / 1000000), (165663 / 500000), (0 / 1), (0 / 1), (15757 / 125000), (31787 / 200000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked241 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked242 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨14, 1, .whole, ![(2 / 25), (2 / 25), (1 / 1)], theta, ![(198187 / 500000), (84423 / 200000), (424557 / 1000000), (0 / 1), (0 / 1), (37191 / 200000), (37191 / 200000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked243 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked244 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨14, 2, .whole, ![(8 / 69), (76 / 1725), (1 / 1)], theta, ![(84883 / 200000), (217671 / 500000), (440501 / 1000000), (0 / 1), (0 / 1), (168967 / 1000000), (222963 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked245 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked246 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨14, 3, .whole, ![(7 / 50), (7 / 50), (18 / 25)], theta, ![(421061 / 1000000), (351681 / 1000000), (257849 / 1000000), (0 / 1), (0 / 1), (28183 / 500000), (6793 / 50000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked247 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked248 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨14, 4, .whole, ![(4 / 25), (0 / 1), (21 / 25)], theta, ![(409439 / 1000000), (436169 / 1000000), (149223 / 500000), (0 / 1), (0 / 1), (66339 / 1000000), (166099 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked249 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked250 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨14, 5, .whole, ![(7 / 25), (0 / 1), (18 / 25)], theta, ![(88103 / 200000), (226941 / 500000), (382779 / 1000000), (0 / 1), (0 / 1), (13173 / 250000), (53607 / 250000), (0 / 1), (7747 / 250000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked251 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked252 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨14, 6, .whole, ![(2 / 5), (57 / 1250), (18 / 25)], theta, ![(26531 / 62500), (228229 / 500000), (441669 / 1000000), (0 / 1), (0 / 1), (0 / 1), (50879 / 250000), (0 / 1), (7721 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked253 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked254 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨14, 7, .whole, ![(2 / 5), (19 / 125), (1 / 1)], theta, ![(403289 / 1000000), (222687 / 500000), (31857 / 100000), (0 / 1), (0 / 1), (0 / 1), (20019 / 250000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked255 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked256 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨14, 8, .whole, ![(2 / 5), (2 / 5), (18 / 25)], theta, ![(442263 / 1000000), (419223 / 1000000), (128911 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked257 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked258 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨14, 9, .whole, ![(2 / 5), (2 / 5), (1 / 1)], theta, ![(236817 / 500000), (487053 / 1000000), (420607 / 1000000), (0 / 1), (0 / 1), (512 / 15625), (16177 / 500000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked259 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked260 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
