module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialPayments
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.LocalTrialCell543FinalV2
/-! Exact original cell543 local graph, closed parameter guards and actual uniform signed tests. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell543
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell543
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def parameters : Parameters := ⟨(543/200), (68/25), (990477755665779/1000000000000000), 1, (1244664909234401/1250000000000000), (249869198106699/250000000000000)⟩
theorem parameters_checked : parameterCheck parameters = true := by decide +kernel
theorem shape_checked : localTemplateCheck .medium nodes parameters = true := by decide +kernel
def finiteCheck : Bool := decide ((0:ℚ) < (boundsAt nodes 26).lo ∧ (0:ℚ) < (boundsAt nodes 53).lo ∧ (0:ℚ) < (boundsAt nodes 131).lo ∧ (0:ℚ) < (boundsAt nodes 139).lo ∧ (0:ℚ) ≤ (boundsAt nodes 150).lo)
theorem finite_checked : finiteCheck = true := by decide +kernel

theorem lower {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < lowerActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact lower_paid .medium parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR hlower

theorem left {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < leftActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact left_paid .medium parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR hleft

theorem upper {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 ≤ upperActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact upper_paid .medium parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR (by decide) hupper
end HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell543
