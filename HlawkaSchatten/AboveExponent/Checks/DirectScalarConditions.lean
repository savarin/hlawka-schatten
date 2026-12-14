/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFrame
public import HlawkaSchatten.AboveExponent.Checks.GuardLowerSoundness
public import HlawkaSchatten.AboveExponent.Comparison.DirectRemainderIdentity

/-! # Actual direct scalar domains from the original closed graph and guards -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

theorem direct_guard_value {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (g : NamedGuard) (hg : g ∈ guards) (hi : g.node < 754) :
    guardHolds g.label ((values (actualBounds nodes) thetaQ p tau mu).getD g.node 0) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr g.node (by change g.node < 754; exact hi)
  rw [boundsAt_take nodes 754 g.node hi] at hb
  have hs := checked_guard_lower hcheck g hg
  change guardHolds g.label ((boundsAt nodes g.node).lo : ℝ) at hs
  cases hstrict : guardStrict g.label with
  | false =>
      have hh : (0 : ℝ) ≤ (boundsAt nodes g.node).lo := by
        simpa only [guardHolds, hstrict, Bool.false_eq_true, ite_false] using hs
      simpa only [guardHolds, hstrict, Bool.false_eq_true, ite_false] using hh.trans hb.1
  | true =>
      have hh : (0 : ℝ) < (boundsAt nodes g.node).lo := by
        simpa only [guardHolds, hstrict, ite_true] using hs
      simpa only [guardHolds, hstrict, ite_true] using hh.trans_le hb.1

theorem Hfixed_eq_remainder {e x y : ℝ} (he : 2 < e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    Hfixed e x y = powerRemainder e x y := by
  exact (powerRemainder_eq_fixed he hx hy hxy).symm

theorem directValue_eq_remainders {p v Y e E : ℝ} (he : 2 < e) (hE : 2 < E)
    (hY : 0 < Y) (hY1 : Y < 1) :
    directValue p v Y e E = min ((p-1-v)*Y^(p-2)/p)
      ((p-1)*(powerRemainder E 1 Y/(E-1)-v*powerRemainder e Y 1/(e-1))) := by
  unfold directValue
  rw [Hfixed_eq_remainder hE (by norm_num) hY.le (ne_of_gt hY1),
    Hfixed_eq_remainder he hY.le (by norm_num) (ne_of_lt hY1)]

structure DirectScalarDomains (p v : ℝ) : Prop where
  v_pos : 0 < v
  v_upper : v < 1
  mean : v*(p-2) < 2

theorem original_direct_input0_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hv : (⟨12,128⟩ : NamedGuard) ∈ guards)
    (hu : (⟨11,140⟩ : NamedGuard) ∈ guards) (hm : (⟨10,149⟩ : NamedGuard) ∈ guards) :
    DirectScalarDomains p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
  have hvv := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨12,128⟩ hv (by decide)
  have huu := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨11,140⟩ hu (by decide)
  have hmm := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨10,149⟩ hm (by decide)
  change 0 < v128 (actualBounds nodes) thetaQ p tau mu at hvv
  change 0 < v140 (actualBounds nodes) thetaQ p tau mu at huu
  change 0 < v149 (actualBounds nodes) thetaQ p tau mu at hmm
  rw [model_128] at hvv
  rw [model_149] at hmm
  have he : v140 (actualBounds nodes) thetaQ p tau mu = 1-((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
    norm_num [v140, v139, v138, v137, model_128, ProjectedCoefficientTemplate.v103,
      EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2]
    <;> ring_nf <;> simp
  rw [he] at huu
  exact ⟨hvv, by linarith only [huu], by linarith only [hmm]⟩

theorem original_direct_input1_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hv : (⟨12,380⟩ : NamedGuard) ∈ guards)
    (hu : (⟨11,392⟩ : NamedGuard) ∈ guards) (hm : (⟨10,401⟩ : NamedGuard) ∈ guards) :
    DirectScalarDomains p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar) := by
  have hvv := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨12,380⟩ hv (by decide)
  have huu := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨11,392⟩ hu (by decide)
  have hmm := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨10,401⟩ hm (by decide)
  change 0 < v380 (actualBounds nodes) thetaQ p tau mu at hvv
  change 0 < v392 (actualBounds nodes) thetaQ p tau mu at huu
  change 0 < v401 (actualBounds nodes) thetaQ p tau mu at hmm
  rw [model_380] at hvv
  rw [model_401] at hmm
  have he : v392 (actualBounds nodes) thetaQ p tau mu = 1-((thetaQ : ℝ)*(normalizedModel p tau mu).nStar) := by
    norm_num [v392, v391, v390, v389, model_380, ProjectedCoefficientTemplate.v103,
      EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2]
    <;> ring_nf <;> simp
  rw [he] at huu
  exact ⟨hvv, by linarith only [huu], by linarith only [hmm]⟩

theorem original_direct_total_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hv : (⟨12,626⟩ : NamedGuard) ∈ guards)
    (hu : (⟨11,633⟩ : NamedGuard) ∈ guards) (hm : (⟨10,642⟩ : NamedGuard) ∈ guards) :
    DirectScalarDomains p ((thetaQ : ℝ)) := by
  have hvv := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨12,626⟩ hv (by decide)
  have huu := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨11,633⟩ hu (by decide)
  have hmm := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨10,642⟩ hm (by decide)
  change 0 < v626 (actualBounds nodes) thetaQ p tau mu at hvv
  change 0 < v633 (actualBounds nodes) thetaQ p tau mu at huu
  change 0 < v642 (actualBounds nodes) thetaQ p tau mu at hmm
  rw [model_626] at hvv
  rw [model_642] at hmm
  have he : v633 (actualBounds nodes) thetaQ p tau mu = 1-((thetaQ : ℝ)) := by
    norm_num [v633, v632, v631, v630, model_626, ProjectedCoefficientTemplate.v103,
      EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2]
    <;> ring_nf <;> simp
  rw [he] at huu
  exact ⟨hvv, by linarith only [huu], by linarith only [hmm]⟩

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
