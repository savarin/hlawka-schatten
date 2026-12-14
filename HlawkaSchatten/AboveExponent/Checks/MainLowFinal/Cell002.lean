module
public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch001
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch002
/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(22679 / 100000), (348373 / 1000000), (471789 / 1000000)]
def params0 : LowParameters :=
  ⟨2, 0, .low, ![(16 / 25), (19 / 50), (19 / 2500)], theta, ![(412543 / 1000000), (42933 / 100000), (5683 / 15625), (89169 / 250000), (0 / 1), (0 / 1), (3551 / 100000), (16571 / 100000), (29707 / 500000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked37 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked38 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.row = true := by
  decide +kernel
def params1 : LowParameters :=
  ⟨2, 1, .low, ![(16 / 25), (19 / 50), (23 / 50)], theta, ![(90651 / 250000), (433113 / 1000000), (116763 / 500000), (123631 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked39 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked40 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.row = true := by
  decide +kernel
def params2 : LowParameters :=
  ⟨2, 2, .low, ![(16 / 25), (16 / 25), (133 / 1250)], theta, ![(9029 / 20000), (11377 / 25000), (22041 / 50000), (428539 / 1000000), (0 / 1), (0 / 1), (0 / 1), (80329 / 500000), (27779 / 1000000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked41 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked42 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.row = true := by
  decide +kernel
def params3 : LowParameters :=
  ⟨2, 3, .low, ![(16 / 25), (16 / 25), (23 / 50)], theta, ![(9249 / 20000), (447879 / 1000000), (361737 / 1000000), (291487 / 1000000), (0 / 1), (0 / 1), (0 / 1), (4843 / 200000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked43 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked44 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.row = true := by
  decide +kernel
def params4 : LowParameters :=
  ⟨2, 4, .low, ![(21 / 25), (19 / 50), (209 / 2500)], theta, ![(448929 / 1000000), (455663 / 1000000), (93011 / 200000), (14351 / 31250), (0 / 1), (0 / 1), (58191 / 1000000), (29821 / 200000), (11853 / 200000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked45 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked46 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.row = true := by
  decide +kernel
def params5 : LowParameters :=
  ⟨2, 5, .low, ![(21 / 25), (19 / 50), (23 / 50)], theta, ![(5642 / 15625), (435543 / 1000000), (14189 / 31250), (227113 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked47 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked48 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.row = true := by
  decide +kernel
def params6 : LowParameters :=
  ⟨2, 6, .low, ![(21 / 25), (16 / 25), (114 / 625)], theta, ![(97747 / 200000), (458547 / 1000000), (477001 / 1000000), (491057 / 1000000), (0 / 1), (0 / 1), (0 / 1), (137271 / 1000000), (2717 / 100000)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked49 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked50 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.row = true := by
  decide +kernel
def params7 : LowParameters :=
  ⟨2, 7, .low, ![(21 / 25), (16 / 25), (23 / 50)], theta, ![(31431 / 62500), (25007 / 50000), (500001 / 1000000), (5907 / 15625), (0 / 1), (0 / 1), (0 / 1), (4851 / 100000), (0 / 1)]⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked51 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked52 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
