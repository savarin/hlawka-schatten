module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperFrameV3
/-! Strict payments from the same original rational guard lower endpoints; no new data. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame
structure Payments (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau : ℝ) : Prop where
  cd_pos : 0 < cd B
  co_pos : 0 < co B
  cw_pos : 0 < cw B
  M_pos : 0 < fixedM B Dq
  Z_pos : 0 < fixedZ B Dq
  D0_le : 1/cd B+(hi B 1)^2/(2*co B) ≤ (Dq:ℝ)
  D_pos : 0 < (Dq:ℝ)
  small_strict : smallValue p tau < fixedGoal B thetaQ Dq
  large_strict : max (ProjectedEndpointTemplate.endpointValue p tau (3/10))
    (ProjectedEndpointTemplate.endpointValue p tau (7/10)) < fixedGoal B thetaQ Dq
def finitePaymentCheck (nodes : List Node) : Bool := decide ((0:ℚ) < (boundsAt nodes 749).lo ∧ (0:ℚ) < (boundsAt nodes 752).lo ∧ (0:ℚ) < (boundsAt nodes 753).lo ∧ (0:ℚ) < (boundsAt nodes 1060).lo ∧ (0:ℚ) < (boundsAt nodes 1072).lo ∧ (0:ℚ) ≤ (boundsAt nodes 1054).lo ∧ (0:ℚ) < (boundsAt nodes 1079).lo ∧ (0:ℚ) < (boundsAt nodes 1081).lo)
theorem payments_sound {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hfinite : finitePaymentCheck nodes = true) : Payments (actualBounds nodes) thetaQ Dq p tau := by
  have hf := of_decide_eq_true hfinite
  rcases hf with ⟨hcd,hco,hcw,hm,hz,hd,hs,hl⟩
  let B := actualBounds nodes
  have hcdL : (0:ℝ) < ((boundsAt nodes 749).lo:ℝ) := by exact_mod_cast hcd
  have hcdR : 0 < cd B := hcdL.trans_le (bound_749 thetaQ Dq p tau mu hinputs hcheck hshape).1
  have hcoL : (0:ℝ) < ((boundsAt nodes 752).lo:ℝ) := by exact_mod_cast hco
  have hcoR : 0 < co B := hcoL.trans_le (bound_752 thetaQ Dq p tau mu hinputs hcheck hshape).1
  have hcwL : (0:ℝ) < ((boundsAt nodes 753).lo:ℝ) := by exact_mod_cast hcw
  have hcwR : 0 < cw B := hcwL.trans_le (bound_753 thetaQ Dq p tau mu hinputs hcheck hshape).1
  have hmR : (0:ℝ) < ((boundsAt nodes 1060).lo:ℝ) := by exact_mod_cast hm
  have b1060 := bound_1060 thetaQ Dq p tau mu hinputs hcheck hshape
  have hzR : (0:ℝ) < ((boundsAt nodes 1072).lo:ℝ) := by exact_mod_cast hz
  have b1072 := bound_1072 thetaQ Dq p tau mu hinputs hcheck hshape
  have hdR : (0:ℝ) ≤ ((boundsAt nodes 1054).lo:ℝ) := by exact_mod_cast hd
  have b1054 := bound_1054 thetaQ Dq p tau mu hinputs hcheck hshape
  have hsR : (0:ℝ) < ((boundsAt nodes 1079).lo:ℝ) := by exact_mod_cast hs
  have b1079 := bound_1079 thetaQ Dq p tau mu hinputs hcheck hshape
  have hlR : (0:ℝ) < ((boundsAt nodes 1081).lo:ℝ) := by exact_mod_cast hl
  have b1081 := bound_1081 thetaQ Dq p tau mu hinputs hcheck hshape
  have hM : 0 < fixedM B Dq := hmR.trans_le b1060.1
  have hZ : 0 < fixedZ B Dq := hzR.trans_le b1072.1
  have hD : 1/cd B+(hi B 1)^2/(2*co B) ≤ (Dq:ℝ) := by linarith only [hdR, b1054.1]
  have hDpos : 0 < (Dq:ℝ) :=
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hcdR)
      (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hcoR).le)).trans_le hD
  have hS : hi B 841 < fixedGoal B thetaQ Dq := by linarith only [hsR, b1079.1]
  have hL : hi B 1044 < fixedGoal B thetaQ Dq := by linarith only [hlR, b1081.1]
  have bS := (bound_841 thetaQ Dq p tau mu hinputs hcheck hshape).2
  have bL := (bound_1044 thetaQ Dq p tau mu hinputs hcheck hshape).2
  exact ⟨hcdR,hcoR,hcwR,hM,hZ,hD,hDpos,bS.trans_lt hS,bL.trans_lt hL⟩
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
