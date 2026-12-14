module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch003
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch004
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(19587 / 200000), (50551 / 125000), (579611 / 1000000)]
def params0 : LowParameters :=
  ⟨9, 0, .high, ![(3 / 5), (0 / 1), (2 / 5)], theta, ![(2176 / 15625), (14577 / 40000), (0 / 1), (75491 / 500000), (0 / 1), (0 / 1), (75473 / 1000000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked149 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked150 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨9, 1, .high, ![(3 / 5), (57 / 2500), (23 / 50)], theta, ![(143613 / 500000), (190959 / 500000), (0 / 1), (287521 / 1000000), (17871 / 1000000), (11741 / 1000000), (14803 / 100000), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked151 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked152 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨9, 2, .high, ![(3 / 5), (6 / 25), (4 / 25)], theta, ![(254529 / 1000000), (82813 / 200000), (0 / 1), (111191 / 500000), (0 / 1), (0 / 1), (7113 / 1000000), (40151 / 1000000), (3513 / 200000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked153 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked154 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨9, 3, .high, ![(3 / 5), (6 / 25), (23 / 50)], theta, ![(8061 / 50000), (198541 / 500000), (0 / 1), (123227 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked155 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked156 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨9, 4, .high, ![(19 / 25), (6 / 25), (0 / 1)], theta, ![(170403 / 500000), (217187 / 500000), (0 / 1), (146743 / 500000), (0 / 1), (0 / 1), (9233 / 200000), (66327 / 1000000), (33059 / 200000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked157 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked158 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨9, 5, .high, ![(21 / 25), (0 / 1), (4 / 25)], theta, ![(8467 / 50000), (114271 / 250000), (0 / 1), (38857 / 200000), (0 / 1), (0 / 1), (97387 / 1000000), (0 / 1), (36581 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked159 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked160 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨9, 6, .high, ![(21 / 25), (4 / 25), (0 / 1)], theta, ![(295319 / 1000000), (6652 / 15625), (0 / 1), (205799 / 1000000), (0 / 1), (0 / 1), (57263 / 1000000), (221 / 4000), (148691 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked161 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked162 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨9, 7, .high, ![(1 / 1), (76 / 1725), (8 / 69)], theta, ![(223909 / 1000000), (424813 / 1000000), (0 / 1), (198803 / 1000000), (0 / 1), (0 / 1), (23279 / 250000), (121 / 8000), (14967 / 200000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked163 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked164 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164.row = true := by
  decide +kernel
def params8 : LowParameters :=
  ⟨9, 8, .high, ![(1 / 1), (8 / 69), (76 / 1725)], theta, ![(162677 / 500000), (222337 / 500000), (0 / 1), (12383 / 50000), (0 / 1), (0 / 1), (12 / 125), (25657 / 500000), (150117 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked165 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked166 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166.row = true := by
  decide +kernel
def params9 : LowParameters :=
  ⟨9, 9, .high, ![(1 / 1), (437 / 2500), (23 / 50)], theta, ![(88083 / 500000), (213977 / 500000), (0 / 1), (104221 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked167 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked168 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168.row = true := by
  decide +kernel
def params10 : LowParameters :=
  ⟨9, 10, .high, ![(1 / 1), (6 / 25), (57 / 625)], theta, ![(180327 / 500000), (412793 / 1000000), (0 / 1), (215159 / 500000), (0 / 1), (0 / 1), (26873 / 500000), (29391 / 500000), (120077 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked169 : params10.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked170 : params10.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170.row = true := by
  decide +kernel
def params11 : LowParameters :=
  ⟨9, 11, .high, ![(1 / 1), (6 / 25), (23 / 50)], theta, ![(166857 / 1000000), (423119 / 1000000), (0 / 1), (26597 / 100000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked171 : params11.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked172 : params11.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
