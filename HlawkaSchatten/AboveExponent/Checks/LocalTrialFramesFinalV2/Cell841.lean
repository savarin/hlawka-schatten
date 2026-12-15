module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialPayments
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.LocalTrialCell841FinalV2
/-! Exact original cell841 local graph, closed parameter guards and actual uniform signed tests. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell841
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell841
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def parameters : Parameters := ⟨(841/200), (421/100), (7402757469865263/10000000000000000), (7422536269648333/10000000000000000), (6443149268018887/10000000000000000), (6458102850623939/10000000000000000)⟩
theorem parameters_checked : parameterCheck parameters = true := by decide +kernel
theorem shape_checked : localTemplateCheck .full nodes parameters = true := by decide +kernel
def finiteCheck : Bool := decide ((0:ℚ) < (boundsAt nodes 26).lo ∧ (0:ℚ) < (boundsAt nodes 53).lo ∧ (0:ℚ) < (boundsAt nodes 131).lo ∧ (0:ℚ) < (boundsAt nodes 139).lo ∧ (0:ℚ) ≤ (boundsAt nodes 150).lo ∧ (0:ℚ) < (boundsAt nodes 161).lo ∧ (0:ℚ) < (boundsAt nodes 188).lo ∧ (0:ℚ) < (boundsAt nodes 256).lo)
theorem finite_checked : finiteCheck = true := by decide +kernel

theorem lower {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < lowerActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact lower_paid .full parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR hlower

theorem left {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < leftActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact left_paid .full parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR hleft

theorem upper {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 ≤ upperActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact upper_paid .full parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR (by decide) hupper

theorem right {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < rightActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmBR : 0 < lo (actualBounds nodes) 161 := by
    change (0:ℝ) < ((boundsAt nodes 161).lo:ℝ)
    exact_mod_cast hmB
  have hnBR : 0 < lo (actualBounds nodes) 188 := by
    change (0:ℝ) < ((boundsAt nodes 188).lo:ℝ)
    exact_mod_cast hnB
  exact right_paid parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmBR hnBR hright
end HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell841
