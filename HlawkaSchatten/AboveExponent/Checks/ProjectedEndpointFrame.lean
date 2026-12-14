module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointEvaluationBlock17
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointMathematicsV3
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def actualBounds (nodes : List Node) (i : Fin 830) : RatBounds := boundsAt nodes i

def endpointTemplateCheck (nodes : List Node) (thetaQ Dq : ℚ) : Bool :=
  templateCheck nodes (skeleton (actualBounds nodes) thetaQ Dq)

theorem endpoint_values_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) nodes
      (values (actualBounds nodes) thetaQ Dq p tau mu) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys = values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  simpa only [hy] using hrel

theorem bound_588 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 588) (let B := actualBounds nodes; smallValue p tau) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 588 (by change 588 < 830; decide)
  change Contains (boundsAt nodes 588) (v588 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_588] at hb
  exact hb
theorem bound_675 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 675) (let B := actualBounds nodes; endpointR p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 675 (by change 675 < 830; decide)
  change Contains (boundsAt nodes 675) (v675 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_675] at hb
  exact hb
theorem bound_680 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 680) (let B := actualBounds nodes; endpointDistance p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 680 (by change 680 < 830; decide)
  change Contains (boundsAt nodes 680) (v680 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_680] at hb
  exact hb
theorem bound_698 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 698) (let B := actualBounds nodes; endpointValue p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 698 (by change 698 < 830; decide)
  change Contains (boundsAt nodes 698) (v698 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_698] at hb
  exact hb
theorem bound_767 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 767) (let B := actualBounds nodes; endpointR p tau (17/25)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 767 (by change 767 < 830; decide)
  change Contains (boundsAt nodes 767) (v767 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_767] at hb
  exact hb
theorem bound_772 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 772) (let B := actualBounds nodes; endpointDistance p tau (17/25)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 772 (by change 772 < 830; decide)
  change Contains (boundsAt nodes 772) (v772 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_772] at hb
  exact hb
theorem bound_790 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 790) (let B := actualBounds nodes; endpointValue p tau (17/25)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 790 (by change 790 < 830; decide)
  change Contains (boundsAt nodes 790) (v790 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_790] at hb
  exact hb
theorem bound_791 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 791) (let B := actualBounds nodes; max (endpointValue p tau (3/10)) (endpointValue p tau (17/25))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 791 (by change 791 < 830; decide)
  change Contains (boundsAt nodes 791) (v791 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_791] at hb
  exact hb
theorem bound_792 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 792) (let B := actualBounds nodes; (Dq : ℝ)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 792 (by change 792 < 830; decide)
  change Contains (boundsAt nodes 792) (v792 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_792] at hb
  exact hb
theorem bound_800 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 800) (let B := actualBounds nodes; 1/cd B+(hi B 1)^2/(2*co B)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 800 (by change 800 < 830; decide)
  change Contains (boundsAt nodes 800) (v800 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_800] at hb
  exact hb
theorem bound_801 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 801) (let B := actualBounds nodes; (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 801 (by change 801 < 830; decide)
  change Contains (boundsAt nodes 801) (v801 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_801] at hb
  exact hb
theorem bound_807 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 807) (let B := actualBounds nodes; fixedM B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 807 (by change 807 < 830; decide)
  change Contains (boundsAt nodes 807) (v807 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_807] at hb
  exact hb
theorem bound_819 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 819) (let B := actualBounds nodes; fixedZ B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 819 (by change 819 < 830; decide)
  change Contains (boundsAt nodes 819) (v819 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_819] at hb
  exact hb
theorem bound_824 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 824) (let B := actualBounds nodes; fixedGoal B thetaQ Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 824 (by change 824 < 830; decide)
  change Contains (boundsAt nodes 824) (v824 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_824] at hb
  exact hb
theorem bound_826 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 826) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 588) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 826 (by change 826 < 830; decide)
  change Contains (boundsAt nodes 826) (v826 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_826] at hb
  exact hb
theorem bound_828 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 828) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 791) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 828 (by change 828 < 830; decide)
  change Contains (boundsAt nodes 828) (v828 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_828] at hb
  exact hb
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
