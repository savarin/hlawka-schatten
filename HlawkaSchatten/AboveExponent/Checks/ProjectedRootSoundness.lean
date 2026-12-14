/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.RootLowerSoundness
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFrameV2

/-! # The original three projected lower-root choices have their actual discriminant guards -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame

set_option maxRecDepth 65536

theorem boundsAt_take (nodes : List Node) {i j : ℕ} (hi : i < j) :
    boundsAt (nodes.take j) i = boundsAt nodes i := by
  simp only [boundsAt, List.map_take, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi]

private theorem template_root_node {nodes : List Node} {thetaQ : ℚ} {i j : Fin 503}
    (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hroot : (skeleton (actualBounds nodes) thetaQ)[j.val]? =
      some ⟨.rootHalf i.val, actualBounds nodes j⟩) :
    ∃ node : Node, nodes[j.val]? = some node ∧ node.operation = .rootHalf i.val ∧
      node.bounds = actualBounds nodes j := by
  have he : (nodes.take 503).map eraseWitness = skeleton (actualBounds nodes) thetaQ :=
    of_decide_eq_true hshape
  have hh := congrArg (fun xs : List Node => xs[j.val]?) he
  rw [hroot] at hh
  rw [List.getElem?_map, List.getElem?_take_of_lt j.isLt] at hh
  cases hn : nodes[j.val]? with
  | none => simp [hn] at hh
  | some node =>
      have hnode : eraseWitness node = ⟨.rootHalf i.val, actualBounds nodes j⟩ := by
        simpa [hn] using hh
      have hbounds : node.bounds = actualBounds nodes j := congrArg Node.bounds hnode
      have hop : erasePowerWitnesses node.operation = .rootHalf i.val :=
        congrArg Node.operation hnode
      have hop' : node.operation = .rootHalf i.val := by
        cases h : node.operation <;> simp_all [erasePowerWitnesses]
      exact ⟨node, rfl, hop', hbounds⟩

theorem projected_root_lower {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    {thetaQ : ℚ} {i j : Fin 503} {D : ℝ}
    (hcheck : graphCheck I nodes guards = true)
    (hshape : projectedTemplateCheck nodes thetaQ = true) (hij : i.val < j.val)
    (hroot : (skeleton (actualBounds nodes) thetaQ)[j.val]? =
      some ⟨.rootHalf i.val, actualBounds nodes j⟩)
    (hdisc : Contains (actualBounds nodes i) D) :
    0 ≤ lo (actualBounds nodes) j ∧ (lo (actualBounds nodes) j)^2 ≤ D := by
  obtain ⟨node, hn, hop, hbounds⟩ := template_root_node hshape hroot
  have hdisc' : Contains (((nodes.take j.val).map Node.bounds).getD i.val ⟨0,0⟩) D := by
    change Contains (boundsAt (nodes.take j.val) i.val) D
    rw [boundsAt_take nodes hij]
    exact hdisc
  have hh := checked_root_lower_square hcheck hn hop hdisc'
  simpa only [hbounds, lo] using hh

theorem original_root0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    let B := actualBounds nodes
    0 ≤ lo B 219 ∧ (lo B 219)^2 ≤ (lo B 157)^2 - (hi B 183)^2/(lo B 134*(lo B 193)^2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 218 (by change 218 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 218) (v218 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes (by decide : 218 < 503)] at hb
  change Contains (actualBounds nodes 218) (v217 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_217] at hb
  exact projected_root_lower hcheck hshape (by decide : (218 : Fin 503).val < (219 : Fin 503).val)
    (by rfl) hb

theorem original_root1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    let B := actualBounds nodes
    0 ≤ lo B 354 ∧ (lo B 354)^2 ≤ (lo B 278)^2 - (hi B 326)^2/(lo B 255*(lo B 334)^2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 353 (by change 353 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 353) (v353 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes (by decide : 353 < 503)] at hb
  change Contains (actualBounds nodes 353) (v352 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_352] at hb
  exact projected_root_lower hcheck hshape (by decide : (353 : Fin 503).val < (354 : Fin 503).val)
    (by rfl) hb

theorem original_root2 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    let B := actualBounds nodes
    0 ≤ lo B 479 ∧ (lo B 479)^2 ≤ (lo B 403)^2 - (hi B 451)^2/(lo B 380*(lo B 459)^2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 478 (by change 478 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 478) (v478 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes (by decide : 478 < 503)] at hb
  change Contains (actualBounds nodes 478) (v477 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_477] at hb
  exact projected_root_lower hcheck hshape (by decide : (478 : Fin 503).val < (479 : Fin 503).val)
    (by rfl) hb

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
