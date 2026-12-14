module
public import HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemanticsV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedDenotation541
/-! Actual normalized mathematical enclosures from the concrete checked graph and verified source shape. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphPrefixSemantics EndpointNormalizedModel541

def boundsAt (nodes : List Node) (i : ℕ) : RatBounds :=
  (nodes.map Node.bounds).getD i ⟨0,0⟩

theorem contains_at {nodes : List Node} {values : List ℝ}
    (hrel : List.Forall₂ (fun node value => Contains node.bounds value) nodes values)
    (i : ℕ) (hi : i < values.length) : Contains (boundsAt nodes i) (values.getD i 0) := by
  induction hrel generalizing i with
  | nil => simp at hi
  | @cons node value ns vs hn ht ih =>
      cases i with
      | zero => simpa [boundsAt, List.getD] using hn
      | succ i =>
          have hi' : i < vs.length := Nat.lt_of_succ_lt_succ hi
          simpa [boundsAt, List.getD] using ih i hi'

def normalizedShapeCheck (nodes : List Node) : Bool :=
  shapeCheck (nodes.take 103) (EndpointFinal.Cell541V2.nodes.take 103)

theorem normalized_values_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : normalizedShapeCheck nodes = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take 103) (realValues p tau mu) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound hinputs hcheck
  have hprefix : evalGraph [p,tau,mu] (nodes.take 103) = some (realValues p tau mu) :=
    (shapeCheck_sound hshape [p,tau,mu]).trans (eval_normalized_prefix p tau mu)
  exact prefix_containment 103 (by rfl) hprefix heval hrel

structure NormalizedModelEnclosed (nodes : List Node) (p tau mu : ℝ) : Prop where
  a_bound : Contains (boundsAt (nodes.take 103) 11) (normalizedModel p tau mu).a
  u_bound : Contains (boundsAt (nodes.take 103) 22) (normalizedModel p tau mu).u
  r_bound : Contains (boundsAt (nodes.take 103) 32) (normalizedModel p tau mu).r
  C_bound : Contains (boundsAt (nodes.take 103) 46) (normalizedModel p tau mu).C
  d_bound : Contains (boundsAt (nodes.take 103) 47) (normalizedModel p tau mu).d
  nStar_bound : Contains (boundsAt (nodes.take 103) 56) (normalizedModel p tau mu).nStar
  PStar_bound : Contains (boundsAt (nodes.take 103) 68) (normalizedModel p tau mu).PStar
  h_bound : Contains (boundsAt (nodes.take 103) 74) (normalizedModel p tau mu).h
  tau_bound : Contains (boundsAt (nodes.take 103) 1) (normalizedModel p tau mu).tau
  lam_bound : Contains (boundsAt (nodes.take 103) 2) (normalizedModel p tau mu).lam
  A_bound : Contains (boundsAt (nodes.take 103) 102) (normalizedModel p tau mu).A

theorem normalized_model_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : normalizedShapeCheck nodes = true) :
    NormalizedModelEnclosed nodes p tau mu := by
  have hrel := normalized_values_enclosed p tau mu hinputs hcheck hshape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hb := contains_at hrel 11 (by simp [realValues])
    have he : (realValues p tau mu).getD 11 0 = (normalizedModel p tau mu).a := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.a (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 22 (by simp [realValues])
    have he : (realValues p tau mu).getD 22 0 = (normalizedModel p tau mu).u := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.u (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 32 (by simp [realValues])
    have he : (realValues p tau mu).getD 32 0 = (normalizedModel p tau mu).r := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.r (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 46 (by simp [realValues])
    have he : (realValues p tau mu).getD 46 0 = (normalizedModel p tau mu).C := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.C (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 47 (by simp [realValues])
    have he : (realValues p tau mu).getD 47 0 = (normalizedModel p tau mu).d := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.d (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 56 (by simp [realValues])
    have he : (realValues p tau mu).getD 56 0 = (normalizedModel p tau mu).nStar := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.nStar (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 68 (by simp [realValues])
    have he : (realValues p tau mu).getD 68 0 = (normalizedModel p tau mu).PStar := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.PStar (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 74 (by simp [realValues])
    have he : (realValues p tau mu).getD 74 0 = (normalizedModel p tau mu).h := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.h (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 1 (by simp [realValues])
    have he : (realValues p tau mu).getD 1 0 = (normalizedModel p tau mu).tau := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.tau (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 2 (by simp [realValues])
    have he : (realValues p tau mu).getD 2 0 = (normalizedModel p tau mu).lam := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.lam (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 102 (by simp [realValues])
    have he : (realValues p tau mu).getD 102 0 = (normalizedModel p tau mu).A := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.A (normalized_model p tau mu)
    rw [he] at hb
    exact hb
end HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
