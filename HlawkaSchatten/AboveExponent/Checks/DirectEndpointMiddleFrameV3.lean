module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleEvaluationBlock17
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleMathematicsV3
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def actualBounds (nodes : List Node) (i : Fin 1080) : RatBounds := boundsAt nodes i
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
theorem bound_749 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 749) (cd (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 749 (by change 749 < 1080; decide)
  change Contains (boundsAt nodes 749) (DirectCoefficientTemplate.v749 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_749] at hb
  exact hb
theorem bound_752 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 752) (co (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 752 (by change 752 < 1080; decide)
  change Contains (boundsAt nodes 752) (DirectCoefficientTemplate.v752 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_752] at hb
  exact hb
theorem bound_753 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 753) (cw (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 753 (by change 753 < 1080; decide)
  change Contains (boundsAt nodes 753) (DirectCoefficientTemplate.v753 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_753] at hb
  exact hb
theorem bound_838 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 838) (let B := actualBounds nodes; smallValue p tau) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 838 (by change 838 < 1080; decide)
  change Contains (boundsAt nodes 838) (v838 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_838] at hb
  exact hb
theorem bound_925 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 925) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointR p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 925 (by change 925 < 1080; decide)
  change Contains (boundsAt nodes 925) (v925 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_925] at hb
  exact hb
theorem bound_930 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 930) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointDistance p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 930 (by change 930 < 1080; decide)
  change Contains (boundsAt nodes 930) (v930 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_930] at hb
  exact hb
theorem bound_948 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 948) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointValue p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 948 (by change 948 < 1080; decide)
  change Contains (boundsAt nodes 948) (v948 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_948] at hb
  exact hb
theorem bound_1017 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1017) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointR p tau (17/25)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1017 (by change 1017 < 1080; decide)
  change Contains (boundsAt nodes 1017) (v1017 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1017] at hb
  exact hb
theorem bound_1022 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1022) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointDistance p tau (17/25)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1022 (by change 1022 < 1080; decide)
  change Contains (boundsAt nodes 1022) (v1022 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1022] at hb
  exact hb
theorem bound_1040 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1040) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointValue p tau (17/25)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1040 (by change 1040 < 1080; decide)
  change Contains (boundsAt nodes 1040) (v1040 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1040] at hb
  exact hb
theorem bound_1041 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1041) (let B := actualBounds nodes; max (ProjectedEndpointTemplate.endpointValue p tau (3/10)) (ProjectedEndpointTemplate.endpointValue p tau (17/25))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1041 (by change 1041 < 1080; decide)
  change Contains (boundsAt nodes 1041) (v1041 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1041] at hb
  exact hb
theorem bound_1042 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1042) (let B := actualBounds nodes; (Dq : ℝ)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1042 (by change 1042 < 1080; decide)
  change Contains (boundsAt nodes 1042) (v1042 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1042] at hb
  exact hb
theorem bound_1050 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1050) (let B := actualBounds nodes; 1/cd B+(hi B 1)^2/(2*co B)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1050 (by change 1050 < 1080; decide)
  change Contains (boundsAt nodes 1050) (v1050 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1050] at hb
  exact hb
theorem bound_1051 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1051) (let B := actualBounds nodes; (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1051 (by change 1051 < 1080; decide)
  change Contains (boundsAt nodes 1051) (v1051 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1051] at hb
  exact hb
theorem bound_1057 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1057) (let B := actualBounds nodes; fixedM B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1057 (by change 1057 < 1080; decide)
  change Contains (boundsAt nodes 1057) (v1057 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1057] at hb
  exact hb
theorem bound_1069 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1069) (let B := actualBounds nodes; fixedZ B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1069 (by change 1069 < 1080; decide)
  change Contains (boundsAt nodes 1069) (v1069 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1069] at hb
  exact hb
theorem bound_1074 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1074) (let B := actualBounds nodes; fixedGoal B thetaQ Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1074 (by change 1074 < 1080; decide)
  change Contains (boundsAt nodes 1074) (v1074 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1074] at hb
  exact hb
theorem bound_1076 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1076) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 838) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1076 (by change 1076 < 1080; decide)
  change Contains (boundsAt nodes 1076) (v1076 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1076] at hb
  exact hb
theorem bound_1078 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1078) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 1041) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1078 (by change 1078 < 1080; decide)
  change Contains (boundsAt nodes 1078) (v1078 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1078] at hb
  exact hb
theorem bound_1079 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1079) (let B := actualBounds nodes; hi B 32) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1079 (by change 1079 < 1080; decide)
  change Contains (boundsAt nodes 1079) (v1079 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1079] at hb
  exact hb
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
