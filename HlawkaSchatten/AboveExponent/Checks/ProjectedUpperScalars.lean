/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedGuardSoundness
public import HlawkaSchatten.AboveExponent.Checks.ProjectedAuxiliarySoundness
public import HlawkaSchatten.AboveExponent.Comparison.PhysicalSelection

/-! # Original first-length projected scalars, with every sign and enclosure discharged -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate

set_option maxRecDepth 65536

structure UpperScalars (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : Prop where
  v_lower : (1/2 : ℝ) ≤ (thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)
  v_upper : (thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50) < 1
  H_pos : 0 < lo B 157
  H_lower : lo B 157 ≤ curvatureHalfWeight p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50))
  alpha_upper : curvatureUpperAlpha p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) ≤ hi B 183
  g_pos : 0 < lo B 193
  g_lower : lo B 193 ≤ (p-1)/2
  mass_pos : 0 < lo B 134
  mass_lower : lo B 134 ≤ (normalizedModel p tau mu).d^p
  y_pos : 0 < lo B 47
  y_lower : lo B 47 ≤ (normalizedModel p tau mu).d
  y_upper : lo B 47 ≤ 1

theorem original_upper_scalars {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu) :
    UpperScalars (actualBounds nodes) thetaQ p tau mu := by
  let B := actualBounds nodes
  have hv := bound_128 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 128 < 503)] at hv
  have hhalf' : (1/2 : ℝ) ≤ lo B 128 := by
    rw [half0_model] at hhalf
    exact sub_nonneg.mp hhalf
  have hV := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨7,142⟩ (hrequired _ (by simp)) (by decide : 142 < 503)
  change 0 < v142 B thetaQ p tau mu at hV
  have hV' : 0 < 1 - ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
    simpa only [v142, v140, v139, v141, model_128, Rat.cast_one, sub_eq_add_neg] using hV
  have hH := bound_157 thetaQ p tau mu hinputs hcheck hshape
  have ha := bound_183 thetaQ p tau mu hinputs hcheck hshape
  have hg := bound_193 thetaQ p tau mu hinputs hcheck hshape
  have hm := bound_134 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 157 < 503)] at hH
  rw [boundsAt_take nodes (by decide : 183 < 503)] at ha
  rw [boundsAt_take nodes (by decide : 193 < 503)] at hg
  rw [boundsAt_take nodes (by decide : 134 < 503)] at hm
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hy := contains_at hr 47 (by change 47 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 47) (EndpointNormalizedModel541.v47 p tau mu) at hy
  rw [boundsAt_take nodes (by decide : 47 < 503), base_47] at hy
  have hy1 := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨9,206⟩ (hrequired _ (by simp)) (by decide : 206 < 503)
  change 0 ≤ v206 B thetaQ p tau mu at hy1
  have hy1' : (normalizedModel p tau mu).d ≤ 1 := by
    have hh : 0 ≤ 1 - (normalizedModel p tau mu).d := by
      simpa only [v206, v205, v204, v203, base_47, Rat.cast_one, sub_eq_add_neg] using hy1
    linarith only [hh]
  refine ⟨hhalf'.trans hv.1, by linarith only [hV'], ?_, ?_, ?_, ?_, hg.1, ?_, hm.1, ?_, hy.1, hy.1.trans hy1'⟩
  · exact projected_guard_lower hcheck 0 157 (hrequired _ (by simp))
  · exact hH.1
  · exact ha.2
  · exact projected_guard_lower hcheck 2 193 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 4 134 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 8 47 (hrequired _ (by simp))

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
