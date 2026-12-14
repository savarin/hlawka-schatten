module
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientEvaluationBlock32
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientMathematics
public import HlawkaSchatten.AboveExponent.Checks.GraphBoundsTakeV2
/-! Actual closed direct-coefficient enclosures, with exponent and Y fences from the same graph. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def actualBounds (nodes : List Node) (i : Fin 754) : RatBounds := boundsAt nodes i

def directTemplateCheck (nodes : List Node) (thetaQ : ℚ) : Bool :=
  templateCheck (nodes.take 754) (skeleton (actualBounds nodes) thetaQ)

theorem direct_values_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take 754)
      (values (actualBounds nodes) thetaQ p tau mu) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound hinputs hcheck
  have hprefix : evalGraph [p,tau,mu] (nodes.take 754) = some (values (actualBounds nodes) thetaQ p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ p tau mu)
  exact prefix_containment 754 (by rfl) hprefix heval hrel

theorem bound_128 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 128) (let B := actualBounds nodes; ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 128 (by change 128 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 128) (v128 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 128 (by decide), model_128] at hb
  exact hb
theorem bound_133 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 133) (let B := actualBounds nodes; (normalizedModel p tau mu).A/(19/50)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 133 (by change 133 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 133) (v133 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 133 (by decide), model_133] at hb
  exact hb
theorem bound_149 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 149) (let B := actualBounds nodes; 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(p-2)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 149 (by change 149 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 149) (v149 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 149 (by decide), model_149] at hb
  exact hb
theorem bound_252 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 252) (let B := actualBounds nodes; directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 47) (lo B 0) (hi B 0)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 252 (by change 252 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 252) (v252 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 252 (by decide), model_252] at hb
  exact hb
theorem bound_253 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 253) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 47) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 253 (by change 253 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 253) (v253 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 253 (by decide), model_253] at hb
  exact hb
theorem bound_269 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 269) (let B := actualBounds nodes; 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(p-2)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 269 (by change 269 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 269) (v269 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 269 (by decide), model_269] at hb
  exact hb
theorem bound_372 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 372) (let B := actualBounds nodes; directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 22) (lo B 0) (hi B 0)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 372 (by change 372 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 372) (v372 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 372 (by decide), model_372] at hb
  exact hb
theorem bound_373 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 373) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 22) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 373 (by change 373 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 373) (v373 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 373 (by decide), model_373] at hb
  exact hb
theorem bound_380 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 380) (let B := actualBounds nodes; ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 380 (by change 380 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 380) (v380 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 380 (by decide), model_380] at hb
  exact hb
theorem bound_385 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 385) (let B := actualBounds nodes; (normalizedModel p tau mu).A) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 385 (by change 385 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 385) (v385 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 385 (by decide), model_385] at hb
  exact hb
theorem bound_401 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 401) (let B := actualBounds nodes; 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar)*(p-2)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 401 (by change 401 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 401) (v401 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 401 (by decide), model_401] at hb
  exact hb
theorem bound_504 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 504) (let B := actualBounds nodes; directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 47) (lo B 0) (hi B 0)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 504 (by change 504 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 504) (v504 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 504 (by decide), model_504] at hb
  exact hb
theorem bound_505 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 505) (let B := actualBounds nodes; (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 47) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 505 (by change 505 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 505) (v505 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 505 (by decide), model_505] at hb
  exact hb
theorem bound_521 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 521) (let B := actualBounds nodes; 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar)*(p-2)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 521 (by change 521 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 521) (v521 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 521 (by decide), model_521] at hb
  exact hb
theorem bound_624 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 624) (let B := actualBounds nodes; directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 22) (lo B 0) (hi B 0)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 624 (by change 624 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 624) (v624 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 624 (by decide), model_624] at hb
  exact hb
theorem bound_625 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 625) (let B := actualBounds nodes; (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 22) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 625 (by change 625 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 625) (v625 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 625 (by decide), model_625] at hb
  exact hb
theorem bound_626 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 626) (let B := actualBounds nodes; (thetaQ:ℝ)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 626 (by change 626 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 626) (v626 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 626 (by decide), model_626] at hb
  exact hb
theorem bound_642 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 642) (let B := actualBounds nodes; 2-(thetaQ:ℝ)*(p-2)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 642 (by change 642 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 642) (v642 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 642 (by decide), model_642] at hb
  exact hb
theorem bound_745 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 745) (let B := actualBounds nodes; directValue p (thetaQ:ℝ) (lo B 11) (lo B 0) (hi B 0)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 745 (by change 745 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 745) (v745 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 745 (by decide), model_745] at hb
  exact hb
theorem bound_746 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 746) (let B := actualBounds nodes; mu*(directValue p (thetaQ:ℝ) (lo B 11) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 746 (by change 746 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 746) (v746 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 746 (by decide), model_746] at hb
  exact hb
theorem bound_749 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 749) (let B := actualBounds nodes; min (lo B 253) (lo B 505)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 749 (by change 749 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 749) (v749 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 749 (by decide), model_749] at hb
  exact hb
theorem bound_752 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 752) (let B := actualBounds nodes; min (lo B 373) (lo B 625)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 752 (by change 752 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 752) (v752 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 752 (by decide), model_752] at hb
  exact hb
theorem bound_753 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 753) (let B := actualBounds nodes; lo B 746) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 753 (by change 753 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 753) (v753 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 753 (by decide), model_753] at hb
  exact hb
theorem exponent_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 0) p := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 0 (by change 0 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 0) p at hb
  rwa [boundsAt_take nodes 754 0 (by decide)] at hb
end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
