module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperEvaluationBlock17
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperMathematicsV3
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def actualBounds (nodes : List Node) (i : Fin 1083) : RatBounds := boundsAt nodes i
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
  have hb := contains_at hr 749 (by change 749 < 1083; decide)
  change Contains (boundsAt nodes 749) (DirectCoefficientTemplate.v749 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_749] at hb
  exact hb
theorem bound_752 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 752) (co (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 752 (by change 752 < 1083; decide)
  change Contains (boundsAt nodes 752) (DirectCoefficientTemplate.v752 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_752] at hb
  exact hb
theorem bound_753 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 753) (cw (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 753 (by change 753 < 1083; decide)
  change Contains (boundsAt nodes 753) (DirectCoefficientTemplate.v753 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_753] at hb
  exact hb
theorem bound_841 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 841) (let B := actualBounds nodes; smallValue p tau) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 841 (by change 841 < 1083; decide)
  change Contains (boundsAt nodes 841) (v841 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_841] at hb
  exact hb
theorem bound_928 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 928) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointR p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 928 (by change 928 < 1083; decide)
  change Contains (boundsAt nodes 928) (v928 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_928] at hb
  exact hb
theorem bound_933 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 933) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointDistance p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 933 (by change 933 < 1083; decide)
  change Contains (boundsAt nodes 933) (v933 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_933] at hb
  exact hb
theorem bound_951 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 951) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointValue p tau (3/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 951 (by change 951 < 1083; decide)
  change Contains (boundsAt nodes 951) (v951 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_951] at hb
  exact hb
theorem bound_1020 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1020) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointR p tau (7/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1020 (by change 1020 < 1083; decide)
  change Contains (boundsAt nodes 1020) (v1020 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1020] at hb
  exact hb
theorem bound_1025 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1025) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointDistance p tau (7/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1025 (by change 1025 < 1083; decide)
  change Contains (boundsAt nodes 1025) (v1025 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1025] at hb
  exact hb
theorem bound_1043 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1043) (let B := actualBounds nodes; ProjectedEndpointTemplate.endpointValue p tau (7/10)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1043 (by change 1043 < 1083; decide)
  change Contains (boundsAt nodes 1043) (v1043 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1043] at hb
  exact hb
theorem bound_1044 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1044) (let B := actualBounds nodes; max (ProjectedEndpointTemplate.endpointValue p tau (3/10)) (ProjectedEndpointTemplate.endpointValue p tau (7/10))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1044 (by change 1044 < 1083; decide)
  change Contains (boundsAt nodes 1044) (v1044 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1044] at hb
  exact hb
theorem bound_1045 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1045) (let B := actualBounds nodes; (Dq : ℝ)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1045 (by change 1045 < 1083; decide)
  change Contains (boundsAt nodes 1045) (v1045 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1045] at hb
  exact hb
theorem bound_1053 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1053) (let B := actualBounds nodes; 1/cd B+(hi B 1)^2/(2*co B)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1053 (by change 1053 < 1083; decide)
  change Contains (boundsAt nodes 1053) (v1053 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1053] at hb
  exact hb
theorem bound_1054 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1054) (let B := actualBounds nodes; (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1054 (by change 1054 < 1083; decide)
  change Contains (boundsAt nodes 1054) (v1054 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1054] at hb
  exact hb
theorem bound_1060 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1060) (let B := actualBounds nodes; fixedM B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1060 (by change 1060 < 1083; decide)
  change Contains (boundsAt nodes 1060) (v1060 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1060] at hb
  exact hb
theorem bound_1072 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1072) (let B := actualBounds nodes; fixedZ B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1072 (by change 1072 < 1083; decide)
  change Contains (boundsAt nodes 1072) (v1072 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1072] at hb
  exact hb
theorem bound_1077 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1077) (let B := actualBounds nodes; fixedGoal B thetaQ Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1077 (by change 1077 < 1083; decide)
  change Contains (boundsAt nodes 1077) (v1077 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1077] at hb
  exact hb
theorem bound_1079 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1079) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 841) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1079 (by change 1079 < 1083; decide)
  change Contains (boundsAt nodes 1079) (v1079 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1079] at hb
  exact hb
theorem bound_1081 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1081) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 1044) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1081 (by change 1081 < 1083; decide)
  change Contains (boundsAt nodes 1081) (v1081 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1081] at hb
  exact hb
theorem bound_1082 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1082) (let B := actualBounds nodes; hi B 32) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1082 (by change 1082 < 1083; decide)
  change Contains (boundsAt nodes 1082) (v1082 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1082] at hb
  exact hb
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
