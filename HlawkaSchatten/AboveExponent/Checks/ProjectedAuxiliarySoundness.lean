module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFrameV2
public import HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
/-! Explicit original half-branch/radicand auxiliary guards on the actual projected prefix. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate SemanticAuxiliary

private theorem auxiliary_bounds_relation {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ (fun node y => Contains node.bounds y) nodes ys) :
    List.Forall₂ Contains (nodes.map Node.bounds) ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hm ht ih => exact List.Forall₂.cons hm ih

theorem frame_auxiliary_sound {nodes : List Node} (thetaQ : ℚ) (p tau mu : ℝ)
    (hframe : List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take 503)
      (values (actualBounds nodes) thetaQ p tau mu)) {guards : List AuxiliaryGuard}
    (haux : auxiliaryGuardsCheck ((nodes.take 503).map Node.bounds).toArray guards = true) :
    ∀ g ∈ guards, ∃ value : ℝ,
      (values (actualBounds nodes) thetaQ p tau mu)[g.node]? = some value ∧ auxiliaryHolds g.tag value := by
  apply auxiliaryGuardsCheck_sound (B := ((nodes.take 503).map Node.bounds).toArray)
  · simpa using auxiliary_bounds_relation hframe
  · exact haux

theorem half0_model (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v160 B thetaQ p tau mu = (B 128).lo - (1/2 : ℝ) := by norm_num [v160,v158,v159]

theorem half1_model (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v281 B thetaQ p tau mu = (1/2 : ℝ) - (B 249).hi := by norm_num [v281,v279,v280]

theorem half2_model (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v406 B thetaQ p tau mu = (1/2 : ℝ) - (B 378).hi := by norm_num [v406,v404,v405]
end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
