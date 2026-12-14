module

public import HlawkaSchatten.AboveExponent.Checks.IndexedGraph

/-! Additional signed guards on actual graph nodes, separate from the historical 43-label schema. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph

structure Guard where
  strict : Bool
  node : ℕ

def holds (g : Guard) (x : ℝ) : Prop := if g.strict then 0 < x else 0 ≤ x

def check (bounds : List RatBounds) (g : Guard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if g.strict then 0 < I.lo else 0 ≤ I.lo)

def graphWithExtraCheck (inputs : List RatBounds) (nodes : List Node)
    (named : List NamedGuard) (extra : List Guard) : Bool :=
  graphCheck inputs nodes named && extra.all (check (nodes.map Node.bounds))

private theorem lookup {I : List RatBounds} {values : List ℝ}
    (h : List.Forall₂ Contains I values) {i : ℕ} {J : RatBounds} (hi : I[i]? = some J) :
    ∃ x : ℝ, values[i]? = some x ∧ Contains J x := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons A x Is xs hx htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst J
          exact ⟨x, rfl, hx⟩
      | succ n =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨y, hy, hm⟩ := ih hi
          exact ⟨y, by simpa only [List.getElem?_cons_succ] using hy, hm⟩

private theorem bounds_relation {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ (fun node y => Contains node.bounds y) nodes ys) :
    List.Forall₂ Contains (nodes.map Node.bounds) ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hm ht ih => exact List.Forall₂.cons hm ih

theorem check_sound {bounds : List RatBounds} {values : List ℝ}
    (hrel : List.Forall₂ Contains bounds values) {g : Guard} (h : check bounds g = true) :
    ∃ x : ℝ, values[g.node]? = some x ∧ holds g x := by
  cases hi : bounds[g.node]? with
  | none => simp [check, hi] at h
  | some I =>
      obtain ⟨x, hx, hmem⟩ := lookup hrel hi
      refine ⟨x, hx, ?_⟩
      cases hb : g.strict with
      | false =>
          simp only [check, hi, hb, Bool.false_eq_true, ite_false] at h
          have hs : (0 : ℚ) ≤ I.lo := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
          have hz : 0 ≤ x := (show (0 : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hs).trans hmem.1
          simpa only [holds, hb, Bool.false_eq_true, ite_false] using hz
      | true =>
          simp only [check, hi, hb, ite_true] at h
          have hs : (0 : ℚ) < I.lo := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
          have hz : 0 < x := (show (0 : ℝ) < (I.lo : ℝ) by exact_mod_cast hs).trans_le hmem.1
          simpa only [holds, hb, ite_true] using hz

theorem graphWithExtraCheck_sound {I : List RatBounds} {inputs : List ℝ}
    {nodes : List Node} {named : List NamedGuard} {extra : List Guard}
    (hI : List.Forall₂ Contains I inputs) (h : graphWithExtraCheck I nodes named extra = true) :
    ∃ ys : List ℝ, evalGraph inputs nodes = some ys ∧
      List.Forall₂ (fun node y => Contains node.bounds y) nodes ys ∧
      (∀ g ∈ named, ∃ x : ℝ, ys[g.node]? = some x ∧ guardHolds g.label x) ∧
      ∀ g ∈ extra, ∃ x : ℝ, ys[g.node]? = some x ∧ holds g x := by
  obtain ⟨hg, he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ys, hv, hr, hn⟩ := graphCheck_sound hI hg
  refine ⟨ys, hv, hr, hn, ?_⟩
  intro g hmem
  exact check_sound (bounds_relation hr) ((List.all_eq_true.mp he) g hmem)

end HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
