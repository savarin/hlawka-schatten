module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
/-! The same local trial supplies the exact three input intervals consumed by the endpoint graph. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex RationalInterval Set

def parameterFrame (P : Parameters) : List RatBounds :=
  [⟨P.e,P.E⟩,⟨P.A,P.B⟩,⟨P.l,P.u⟩]

theorem parameterFrame_contains (P : Parameters) {p tau m : ℝ}
    (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (htau : tau ∈ Ioo (P.A:ℝ) (P.B:ℝ)) (hm : m ∈ Ioc (P.l:ℝ) (P.u:ℝ)) :
    List.Forall₂ Contains (parameterFrame P) [p,tau,m] := by
  exact .cons ⟨hep,hpE⟩ (.cons ⟨htau.1.le,htau.2.le⟩ (.cons ⟨hm.1.le,hm.2⟩ .nil))
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
