module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientEvaluationBlock26V2
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientMathematics
public import HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrameV2
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def actualBounds (nodes : List Node) (i : Fin 503) : RatBounds := boundsAt nodes i

def projectedTemplateCheck (nodes : List Node) (thetaQ : ℚ) : Bool :=
  templateCheck (nodes.take 503) (skeleton (actualBounds nodes) thetaQ)

theorem projected_values_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take 503)
      (values (actualBounds nodes) thetaQ p tau mu) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound hinputs hcheck
  have hprefix : evalGraph [p,tau,mu] (nodes.take 503) = some (values (actualBounds nodes) thetaQ p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ p tau mu)
  exact prefix_containment 503 (by rfl) hprefix heval hrel

theorem bound_128 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 128) (let B := actualBounds nodes; ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50))) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 128 (by change 128 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 128) (v128 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_128] at hb
  exact hb
theorem bound_133 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 133) (let B := actualBounds nodes; (normalizedModel p tau mu).A / (19/50)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 133 (by change 133 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 133) (v133 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_133] at hb
  exact hb
theorem bound_134 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 134) (let B := actualBounds nodes; (normalizedModel p tau mu).d ^ p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 134 (by change 134 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 134) (v134 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_134] at hb
  exact hb
theorem bound_157 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 157) (let B := actualBounds nodes; (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50)))/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 157 (by change 157 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 157) (v157 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_157] at hb
  exact hb
theorem bound_183 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 183) (let B := actualBounds nodes; (p-1)*(p-2)*(2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50))-1)/6) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 183 (by change 183 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 183) (v183 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_183] at hb
  exact hb
theorem bound_193 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 193) (let B := actualBounds nodes; (p-1)/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 193 (by change 193 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 193) (v193 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_193] at hb
  exact hb
theorem bound_217 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 217) (let B := actualBounds nodes; (lo B 157)^2 - (hi B 183)^2 / (lo B 134 * (lo B 193)^2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 217 (by change 217 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 217) (v217 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_217] at hb
  exact hb
theorem bound_225 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 225) (let B := actualBounds nodes; selected0 B) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 225 (by change 225 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 225) (v225 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_225] at hb
  exact hb
theorem bound_235 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 235) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).d^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 235 (by change 235 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 235) (v235 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_235] at hb
  exact hb
theorem bound_242 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 242) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).u^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 242 (by change 242 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 242) (v242 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_242] at hb
  exact hb
theorem bound_249 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 249) (let B := actualBounds nodes; ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 249 (by change 249 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 249) (v249 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_249] at hb
  exact hb
theorem bound_254 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 254) (let B := actualBounds nodes; (normalizedModel p tau mu).A) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 254 (by change 254 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 254) (v254 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_254] at hb
  exact hb
theorem bound_255 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 255) (let B := actualBounds nodes; (normalizedModel p tau mu).d^p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 255 (by change 255 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 255) (v255 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_255] at hb
  exact hb
theorem bound_278 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 278) (let B := actualBounds nodes; (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 278 (by change 278 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 278) (v278 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_278] at hb
  exact hb
theorem bound_326 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 326) (let B := actualBounds nodes; (p-1)*(p-2)*((1-2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/6+(3-p)*max (1-3*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar)) 0/24)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 326 (by change 326 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 326) (v326 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_326] at hb
  exact hb
theorem bound_334 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 334) (let B := actualBounds nodes; (p-1)/p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 334 (by change 334 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 334) (v334 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_334] at hb
  exact hb
theorem bound_352 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 352) (let B := actualBounds nodes; (lo B 278)^2 - (hi B 326)^2 / (lo B 255 * (lo B 334)^2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 352 (by change 352 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 352) (v352 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_352] at hb
  exact hb
theorem bound_360 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 360) (let B := actualBounds nodes; selected1 B) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 360 (by change 360 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 360) (v360 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_360] at hb
  exact hb
theorem bound_370 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 370) (let B := actualBounds nodes; (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).d^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 370 (by change 370 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 370) (v370 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_370] at hb
  exact hb
theorem bound_377 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 377) (let B := actualBounds nodes; (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).u^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 377 (by change 377 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 377) (v377 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_377] at hb
  exact hb
theorem bound_403 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 403) (let B := actualBounds nodes; (p-1)*(1-(thetaQ : ℝ))/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 403 (by change 403 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 403) (v403 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_403] at hb
  exact hb
theorem bound_451 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 451) (let B := actualBounds nodes; (p-1)*(p-2)*((1-2*(thetaQ : ℝ))/6+(3-p)*max (1-3*(thetaQ : ℝ)) 0/24)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 451 (by change 451 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 451) (v451 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_451] at hb
  exact hb
theorem bound_459 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 459) (let B := actualBounds nodes; (p-1)/p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 459 (by change 459 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 459) (v459 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_459] at hb
  exact hb
theorem bound_477 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 477) (let B := actualBounds nodes; (lo B 403)^2 - (hi B 451)^2 / (lo B 380 * (lo B 459)^2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 477 (by change 477 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 477) (v477 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_477] at hb
  exact hb
theorem bound_485 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 485) (let B := actualBounds nodes; selected2 B) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 485 (by change 485 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 485) (v485 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_485] at hb
  exact hb
theorem bound_495 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 495) (let B := actualBounds nodes; mu * selected2 B * (normalizedModel p tau mu).a^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 495 (by change 495 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 495) (v495 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_495] at hb
  exact hb
theorem bound_498 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 498) (let B := actualBounds nodes; min (lo B 235) (lo B 370)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 498 (by change 498 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 498) (v498 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_498] at hb
  exact hb
theorem bound_501 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 501) (let B := actualBounds nodes; min (lo B 242) (lo B 377)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 501 (by change 501 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 501) (v501 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_501] at hb
  exact hb
theorem bound_502 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 502) (let B := actualBounds nodes; lo B 495) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 502 (by change 502 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 502) (v502 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_502] at hb
  exact hb
end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
