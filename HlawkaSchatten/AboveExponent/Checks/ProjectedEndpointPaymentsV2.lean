module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFrame
public import HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuardsV2
/-! Actual small/two-endpoint strict payments, with positive coefficients and the original frozen D. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Payments (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau : ℝ) : Prop where
  cd_pos : 0 < cd B
  co_pos : 0 < co B
  cw_pos : 0 < cw B
  M_pos : 0 < fixedM B Dq
  Z_pos : 0 < fixedZ B Dq
  D0_le : 1 / cd B + (hi B 1)^2 / (2*co B) ≤ (Dq : ℝ)
  D_pos : 0 < (Dq : ℝ)
  small_strict : smallValue p tau < fixedGoal B thetaQ Dq
  large_strict : max (endpointValue p tau (3/10)) (endpointValue p tau (17/25)) < fixedGoal B thetaQ Dq

private theorem bounds_relation {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ (fun node y => Contains node.bounds y) nodes ys) :
    List.Forall₂ Contains (nodes.map Node.bounds) ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hm ht ih => exact List.Forall₂.cons hm ih

theorem payments_sound {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hcd : (⟨22,498⟩ : NamedGuard) ∈ guards) (hco : (⟨23,501⟩ : NamedGuard) ∈ guards)
    (hcw : (⟨24,502⟩ : NamedGuard) ∈ guards) (hM : (⟨36,807⟩ : NamedGuard) ∈ guards)
    (hZ : (⟨37,819⟩ : NamedGuard) ∈ guards) (hS : (⟨39,826⟩ : NamedGuard) ∈ guards)
    (hL : (⟨38,828⟩ : NamedGuard) ∈ guards)
    (hD : ExtraGraphGuards.check (nodes.map Node.bounds) ⟨false,801⟩ = true) :
    Payments (actualBounds nodes) thetaQ Dq p tau := by
  let B := actualBounds nodes
  obtain ⟨ys,heval,hrel,hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values B thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton B thetaQ Dq p tau mu)
  have hy : ys = values B thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  have hcdpos : 0 < cd B := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨22,498⟩ hcd
    change some (ProjectedCoefficientTemplate.v498 (prefixBounds B) thetaQ p tau mu) = some x at hx
    rw [ProjectedCoefficientTemplate.model_498] at hx
    have he : cd B = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (22 : Fin 43) = true by decide)] using hpos
  have hcopos : 0 < co B := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨23,501⟩ hco
    change some (ProjectedCoefficientTemplate.v501 (prefixBounds B) thetaQ p tau mu) = some x at hx
    rw [ProjectedCoefficientTemplate.model_501] at hx
    have he : co B = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (23 : Fin 43) = true by decide)] using hpos
  have hcwpos : 0 < cw B := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨24,502⟩ hcw
    change some (ProjectedCoefficientTemplate.v502 (prefixBounds B) thetaQ p tau mu) = some x at hx
    rw [ProjectedCoefficientTemplate.model_502] at hx
    have he : cw B = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (24 : Fin 43) = true by decide)] using hpos
  have hmpos : 0 < fixedM B Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨36,807⟩ hM
    change some (v807 B thetaQ Dq p tau mu) = some x at hx
    rw [model_807] at hx
    have he : fixedM B Dq = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (36 : Fin 43) = true by decide)] using hpos
  have hzpos : 0 < fixedZ B Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨37,819⟩ hZ
    change some (v819 B thetaQ Dq p tau mu) = some x at hx
    rw [model_819] at hx
    have he : fixedZ B Dq = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (37 : Fin 43) = true by decide)] using hpos
  have hsmall : hi B 588 < fixedGoal B thetaQ Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨39,826⟩ hS
    change some (v826 B thetaQ Dq p tau mu) = some x at hx
    rw [model_826] at hx
    have he : fixedGoal B thetaQ Dq - hi B 588 = x := Option.some.inj hx
    have hh : 0 < fixedGoal B thetaQ Dq - hi B 588 := by
      simpa [← he, guardHolds, (show guardStrict (39 : Fin 43) = true by decide)] using hpos
    linarith only [hh]
  have hlarge : hi B 791 < fixedGoal B thetaQ Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨38,828⟩ hL
    change some (v828 B thetaQ Dq p tau mu) = some x at hx
    rw [model_828] at hx
    have he : fixedGoal B thetaQ Dq - hi B 791 = x := Option.some.inj hx
    have hh : 0 < fixedGoal B thetaQ Dq - hi B 791 := by
      simpa [← he, guardHolds, (show guardStrict (38 : Fin 43) = true by decide)] using hpos
    linarith only [hh]
  have hbr := bounds_relation hrel
  obtain ⟨x,hx,hpos⟩ := ExtraGraphGuards.check_sound hbr hD
  change some (v801 B thetaQ Dq p tau mu) = some x at hx
  rw [model_801] at hx
  have he : (Dq : ℝ) - (1/cd B+(hi B 1)^2/(2*co B)) = x := Option.some.inj hx
  have hd0 : 1/cd B+(hi B 1)^2/(2*co B) ≤ (Dq : ℝ) := by
    have hh : 0 ≤ (Dq : ℝ) - (1/cd B+(hi B 1)^2/(2*co B)) := by
      simpa [← he, ExtraGraphGuards.holds] using hpos
    linarith only [hh]
  have hdpos : 0 < (Dq : ℝ) :=
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hcdpos)
      (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hcopos).le)).trans_le hd0
  have hs := (bound_588 thetaQ Dq p tau mu hinputs hcheck hshape).2
  have hl := (bound_791 thetaQ Dq p tau mu hinputs hcheck hshape).2
  change smallValue p tau ≤ hi B 588 at hs
  change max (endpointValue p tau (3/10)) (endpointValue p tau (17/25)) ≤ hi B 791 at hl
  exact ⟨hcdpos,hcopos,hcwpos,hmpos,hzpos,hd0,hdpos,hs.trans_lt hsmall,hl.trans_lt hlarge⟩
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
