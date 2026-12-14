module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFrameV2
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialUniformEnclosures
/-! Uniform actual local-trial quantities from original finite graph, source shape, and computed lower fences. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph LocalTrialEnclosures NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem gamma_bounds (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    {p : ℝ} (he : 0 < (P.e:ℝ)) (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ)) :
    gammaLo (actualBounds nodes) ≤ trialGamma p ∧ trialGamma p ≤ gammaHi (actualBounds nodes) := by
  have h4 := bound_4 mode P hcheck hshape (by cases mode <;> decide)
  have h12 := bound_12 mode P hcheck hshape (by cases mode <;> decide)
  exact gamma_endpoint_bounds he hep hpE h4.1 h12.2

theorem pointA_bounds (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    {p : ℝ} (he : 1 ≤ (P.e:ℝ)) (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (ht0 : 0 ≤ (P.A:ℝ)) (ht1 : (P.A:ℝ) ≤ 1)
    (hML0 : 0 < lo (actualBounds nodes) 26) (hNL0 : 0 < lo (actualBounds nodes) 53) :
    (lo (actualBounds nodes) 26 ≤ trialM (P.A:ℝ) p ∧ trialM (P.A:ℝ) p ≤ hi (actualBounds nodes) 38) ∧
    (lo (actualBounds nodes) 53 ≤ trialN (P.A:ℝ) p ∧ trialN (P.A:ℝ) p ≤ hi (actualBounds nodes) 68) ∧
    (lo (actualBounds nodes) 79 ≤ trialX (P.A:ℝ) p ∧ trialX (P.A:ℝ) p ≤ hi (actualBounds nodes) 90) ∧
    (lo (actualBounds nodes) 101 ≤ trialY (P.A:ℝ) p ∧ trialY (P.A:ℝ) p ≤ hi (actualBounds nodes) 112) := by
  have h26 := bound_26 mode P hcheck hshape (by cases mode <;> decide)
  have h38 := bound_38 mode P hcheck hshape (by cases mode <;> decide)
  have h53 := bound_53 mode P hcheck hshape (by cases mode <;> decide)
  have h68 := bound_68 mode P hcheck hshape (by cases mode <;> decide)
  have h79 := bound_79 mode P hcheck hshape (by cases mode <;> decide)
  have h90 := bound_90 mode P hcheck hshape (by cases mode <;> decide)
  have h101 := bound_101 mode P hcheck hshape (by cases mode <;> decide)
  have h112 := bound_112 mode P hcheck hshape (by cases mode <;> decide)
  exact point_endpoint_bounds he hep hpE ht0 ht1 hML0 hNL0
    h26.1 h38.2 h53.1 h68.2 h79.1 h90.2 h101.1 h112.2

theorem pointB_bounds (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck .full nodes P = true)
    {p : ℝ} (he : 1 ≤ (P.e:ℝ)) (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (ht0 : 0 ≤ (P.B:ℝ)) (ht1 : (P.B:ℝ) ≤ 1)
    (hML0 : 0 < lo (actualBounds nodes) 161) (hNL0 : 0 < lo (actualBounds nodes) 188) :
    (lo (actualBounds nodes) 161 ≤ trialM (P.B:ℝ) p ∧ trialM (P.B:ℝ) p ≤ hi (actualBounds nodes) 173) ∧
    (lo (actualBounds nodes) 188 ≤ trialN (P.B:ℝ) p ∧ trialN (P.B:ℝ) p ≤ hi (actualBounds nodes) 203) ∧
    (lo (actualBounds nodes) 214 ≤ trialX (P.B:ℝ) p ∧ trialX (P.B:ℝ) p ≤ hi (actualBounds nodes) 225) ∧
    (lo (actualBounds nodes) 236 ≤ trialY (P.B:ℝ) p ∧ trialY (P.B:ℝ) p ≤ hi (actualBounds nodes) 247) := by
  have h161 := bound_161 .full P hcheck hshape (by decide)
  have h173 := bound_173 .full P hcheck hshape (by decide)
  have h188 := bound_188 .full P hcheck hshape (by decide)
  have h203 := bound_203 .full P hcheck hshape (by decide)
  have h214 := bound_214 .full P hcheck hshape (by decide)
  have h225 := bound_225 .full P hcheck hshape (by decide)
  have h236 := bound_236 .full P hcheck hshape (by decide)
  have h247 := bound_247 .full P hcheck hshape (by decide)
  exact point_endpoint_bounds he hep hpE ht0 ht1 hML0 hNL0
    h161.1 h173.2 h188.1 h203.2 h214.1 h225.2 h236.1 h247.2

end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
