/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedUpperScalars
/-! # Original two lower-branch projected scalar enclosures -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

structure LowerScalars (B : Fin 503 → RatBounds) (p v mass : ℝ)
    (Hidx aidx gidx midx : Fin 503) : Prop where
  v_lower : (1/4 : ℝ) ≤ v
  v_upper : v ≤ 1/2
  H_pos : 0 < lo B Hidx
  H_lower : lo B Hidx ≤ curvatureHalfWeight p v
  alpha_upper : curvatureLowerAlpha p v ≤ hi B aidx
  g_pos : 0 < lo B gidx
  g_lower : lo B gidx ≤ (p-1)/p
  mass_pos : 0 < lo B midx
  mass_lower : lo B midx ≤ mass

theorem original_lower_scalars1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu) :
    LowerScalars (actualBounds nodes) p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar) ((normalizedModel p tau mu).d^p) 278 326 334 255 := by
  let B := actualBounds nodes
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hv := bound_249 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 249 < 503)] at hv
  have hhalf' : hi B 249 ≤ (1/2 : ℝ) := by
    rw [half1_model] at hhalf
    exact sub_nonneg.mp hhalf
  have hq := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨6,259⟩ (hrequired _ (by simp)) (by decide : 259 < 503)
  change 0 ≤ v259 B thetaQ p tau mu at hq
  have hq' : (1/4 : ℝ) ≤ (thetaQ : ℝ)*(normalizedModel p tau mu).nStar := by
    norm_num [v259, v258, v257, v256, model_249] at hq
    linarith only [hq]
  have hH := bound_278 thetaQ p tau mu hinputs hcheck hshape
  have ha := bound_326 thetaQ p tau mu hinputs hcheck hshape
  have hg := bound_334 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 278 < 503)] at hH
  rw [boundsAt_take nodes (by decide : 326 < 503)] at ha
  rw [boundsAt_take nodes (by decide : 334 < 503)] at hg
  have hm := bound_255 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 255 < 503)] at hm
  refine ⟨hq', hv.2.trans hhalf', ?_, hH.1, ha.2, ?_, hg.1, ?_, hm.1⟩
  · exact projected_guard_lower hcheck 0 278 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 2 334 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 4 255 (hrequired _ (by simp))

theorem original_lower_scalars2 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu) :
    LowerScalars (actualBounds nodes) p ((thetaQ : ℝ)) ((1/3 : ℝ)) 403 451 459 380 := by
  let B := actualBounds nodes
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hv := contains_at hr 378 (by change 378 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 378) (thetaQ : ℝ) at hv
  rw [boundsAt_take nodes (by decide : 378 < 503)] at hv
  have hhalf' : hi B 378 ≤ (1/2 : ℝ) := by
    rw [half2_model] at hhalf
    exact sub_nonneg.mp hhalf
  have hq := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨6,384⟩ (hrequired _ (by simp)) (by decide : 384 < 503)
  change 0 ≤ v384 B thetaQ p tau mu at hq
  have hq' : (1/4 : ℝ) ≤ (thetaQ : ℝ) := by
    norm_num [v384, v383, v382, v381, v378, v103] at hq
    linarith only [hq]
  have hH := bound_403 thetaQ p tau mu hinputs hcheck hshape
  have ha := bound_451 thetaQ p tau mu hinputs hcheck hshape
  have hg := bound_459 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 403 < 503)] at hH
  rw [boundsAt_take nodes (by decide : 451 < 503)] at ha
  rw [boundsAt_take nodes (by decide : 459 < 503)] at hg
  have hm := contains_at hr 380 (by change 380 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 380) (v380 B thetaQ p tau mu) at hm
  rw [boundsAt_take nodes (by decide : 380 < 503)] at hm
  norm_num only [v380, v379, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hm
  refine ⟨hq', hv.2.trans hhalf', ?_, hH.1, ha.2, ?_, hg.1, ?_, hm.1⟩
  · exact projected_guard_lower hcheck 0 403 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 2 459 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 4 380 (hrequired _ (by simp))

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
