module

public import HlawkaSchatten.AboveExponent.Checks.IndexedGraph

/-! Auxiliary sign predicates for a checked arithmetic graph, without a source-coverage claim. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed

structure AuxiliaryGuard where
  tag : Fin 11
  node : ℕ

def auxiliaryStrict (tag : Fin 11) : Bool :=
  ![false, false, false, false, false, false, true, true, true, false, true] tag

def auxiliaryHolds (tag : Fin 11) (x : ℝ) : Prop :=
  if auxiliaryStrict tag then 0 < x else 0 ≤ x

def auxiliaryCheck (bounds : Array RatBounds) (g : AuxiliaryGuard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if auxiliaryStrict g.tag then 0 < I.lo else 0 ≤ I.lo)

def auxiliaryGuardsCheck (bounds : Array RatBounds) (guards : List AuxiliaryGuard) : Bool :=
  guards.all (auxiliaryCheck bounds)

def jointGraphCheck (inputs : Array RatBounds) (nodes : List Node)
    (named : List NamedGuard) (aux : List AuxiliaryGuard) : Bool :=
  indexedGraphCheck inputs nodes named &&
    auxiliaryGuardsCheck (nodes.toArray.map Node.bounds) aux

private theorem lookup_relation {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {i : ℕ} {a : α} (hi : as[i]? = some a) :
    ∃ b : β, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a₀ b₀ as bs hab htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst a
          exact ⟨b₀, rfl, hab⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hi
          rcases ih hi with ⟨b, hb, hr⟩
          exact ⟨b, by simpa only [List.getElem?_cons_succ] using hb, hr⟩

private theorem bounds_relation {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ (fun node y => Contains node.bounds y) nodes ys) :
    List.Forall₂ Contains (nodes.map Node.bounds) ys := by
  induction nodes generalizing ys with
  | nil => cases h; exact List.Forall₂.nil
  | cons node ns ih =>
      cases h with
      | cons hc ht => exact List.Forall₂.cons hc (ih ht)

theorem auxiliaryCheck_sound {B : Array RatBounds} {ys : List ℝ} {g : AuxiliaryGuard}
    (hB : List.Forall₂ Contains B.toList ys) (h : auxiliaryCheck B g = true) :
    ∃ y : ℝ, ys[g.node]? = some y ∧ auxiliaryHolds g.tag y := by
  cases hi : B[g.node]? with
  | none => simp [auxiliaryCheck, hi] at h
  | some J =>
      have hp : (validCheck J &&
          decide (if auxiliaryStrict g.tag then 0 < J.lo else 0 ≤ J.lo : Prop)) = true := by
        simpa only [auxiliaryCheck, hi] using h
      have hs : (if auxiliaryStrict g.tag then 0 < J.lo else 0 ≤ J.lo : Prop) :=
        of_decide_eq_true ((Bool.and_eq_true_iff.mp hp).2)
      have hi' : B.toList[g.node]? = some J := by
        simpa only [Array.getElem?_toList] using hi
      rcases lookup_relation hB hi' with ⟨y, hy, hmem⟩
      refine ⟨y, hy, ?_⟩
      cases hstrict : auxiliaryStrict g.tag with
      | false =>
          simp only [hstrict, Bool.false_eq_true, ite_false] at hs
          have hz : 0 ≤ y :=
            (show (0 : ℝ) ≤ (J.lo : ℝ) by exact_mod_cast hs).trans hmem.1
          simpa only [auxiliaryHolds, hstrict, Bool.false_eq_true, ite_false] using hz
      | true =>
          simp only [hstrict, ite_true] at hs
          have hz : 0 < y :=
            (show (0 : ℝ) < (J.lo : ℝ) by exact_mod_cast hs).trans_le hmem.1
          simpa only [auxiliaryHolds, hstrict, ite_true] using hz

theorem auxiliaryGuardsCheck_sound {B : Array RatBounds} {ys : List ℝ}
    {guards : List AuxiliaryGuard} (hB : List.Forall₂ Contains B.toList ys)
    (h : auxiliaryGuardsCheck B guards = true) :
    ∀ g ∈ guards, ∃ y : ℝ, ys[g.node]? = some y ∧ auxiliaryHolds g.tag y := by
  intro g hg
  exact auxiliaryCheck_sound hB ((List.all_eq_true.mp h) g hg)

theorem jointGraphCheck_sound {I : Array RatBounds} {x : List ℝ} {nodes : List Node}
    {named : List NamedGuard} {aux : List AuxiliaryGuard}
    (hI : List.Forall₂ Contains I.toList x) (h : jointGraphCheck I nodes named aux = true) :
    ∃ ys : List ℝ, evalGraph x nodes = some ys ∧
      List.Forall₂ (fun node y => Contains node.bounds y) nodes ys ∧
      (∀ g ∈ named, ∃ y : ℝ, ys[g.node]? = some y ∧ guardHolds g.label y) ∧
      (∀ g ∈ aux, ∃ y : ℝ, ys[g.node]? = some y ∧ auxiliaryHolds g.tag y) := by
  have hp : (indexedGraphCheck I nodes named &&
      auxiliaryGuardsCheck (nodes.toArray.map Node.bounds) aux) = true := h
  rcases Bool.and_eq_true_iff.mp hp with ⟨hgraph, haux⟩
  rcases indexedGraphCheck_sound hI hgraph with ⟨ys, heval, hrel, hnamed⟩
  refine ⟨ys, heval, hrel, hnamed, ?_⟩
  have hB : List.Forall₂ Contains (nodes.map Node.bounds) ys := bounds_relation hrel
  have hBA : List.Forall₂ Contains (nodes.toArray.map Node.bounds).toList ys := by
    simpa only [Array.toList_map, List.toList_toArray] using hB
  exact auxiliaryGuardsCheck_sound hBA haux

end HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
