module

public import HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
public import Init.Data.Array.Lemmas

/-! Indexed reduction of the exact logical graph checker; finite instances remain separate. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph

def indexedReadOne {α β : Type} (data : Array α) (i : ℕ) (f : α → β) : Option β :=
  (data[i]?).map f

def indexedReadTwo {α β : Type} (data : Array α) (i j : ℕ) (f : α → α → β) : Option β := do
  let a ← data[i]?
  let b ← data[j]?
  pure (f a b)

def indexedPrimitiveBounds (inputs prior : Array RatBounds) (op : Operation)
    (candidate : RatBounds) : Option RatBounds :=
  match op with
  | .input i => inputs[i]?
  | .rational q => some (RatBounds.point q)
  | .endpoint i upper =>
      indexedReadOne prior i (fun I => RatBounds.point (if upper then I.hi else I.lo))
  | .copy i => prior[i]?
  | .add i j => indexedReadTwo prior i j RatBounds.add
  | .sub i j => indexedReadTwo prior i j RatBounds.sub
  | .mul i j => indexedReadTwo prior i j RatBounds.mul
  | .divide i j => do
      let I ← prior[i]?
      let J ← prior[j]?
      if 0 < J.lo then some (positiveDivide I J) else none
  | .negate i => indexedReadOne prior i negate
  | .square i => indexedReadOne prior i (fun I => natImage I 2)
  | .natPower i m =>
      if m ≤ 16 then indexedReadOne prior i (fun I => natImage I m) else none
  | .rootHalf i => do
      let I ← prior[i]?
      if RationalPower.rootFence I 1 2 candidate.lo candidate.hi then some candidate else none
  | .realPower i j P N => do
      let I ← prior[i]?
      let Q ← prior[j]?
      if signedPowerCheck I Q P N then some (signedPowerOutput I Q P N) else none
  | .maximum i j => indexedReadTwo prior i j maximumBounds
  | .minimum i j => indexedReadTwo prior i j minimumBounds

def indexedNodeCheck (inputs prior : Array RatBounds) (node : Node) : Bool :=
  referencesCheck inputs.size prior.size node.operation &&
    (match indexedPrimitiveBounds inputs prior node.operation node.bounds with
    | none => false
    | some raw => enclosureCheck raw node.bounds)

def indexedCheckFrom (inputs prior : Array RatBounds) : List Node → Bool
  | [] => true
  | node :: ns =>
      indexedNodeCheck inputs prior node && indexedCheckFrom inputs (prior.push node.bounds) ns

def indexedCheckGuard (bounds : Array RatBounds) (g : NamedGuard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if guardStrict g.label then 0 < I.lo else 0 ≤ I.lo)

def indexedGraphCheck (inputs : Array RatBounds) (nodes : List Node)
    (guards : List NamedGuard) : Bool :=
  (inputs.all validCheck && indexedCheckFrom inputs #[] nodes) &&
    guards.all (indexedCheckGuard (nodes.toArray.map Node.bounds))

private theorem indexedReadOne_eq {α β : Type} (data : Array α) (i : ℕ) (f : α → β) :
    indexedReadOne data i f = readOne data.toList i f := by
  simp only [indexedReadOne, readOne, Array.getElem?_toList]

private theorem indexedReadTwo_eq {α β : Type} (data : Array α) (i j : ℕ) (f : α → α → β) :
    indexedReadTwo data i j f = readTwo data.toList i j f := by
  simp only [indexedReadTwo, readTwo, Array.getElem?_toList]

theorem indexedPrimitiveBounds_eq (I B : Array RatBounds) (op : Operation) (candidate : RatBounds) :
    indexedPrimitiveBounds I B op candidate = primitiveBounds I.toList B.toList op candidate := by
  cases op <;> simp only [indexedPrimitiveBounds, primitiveBounds,
    indexedReadOne_eq, indexedReadTwo_eq, Array.getElem?_toList]

theorem indexedNodeCheck_eq (I B : Array RatBounds) (node : Node) :
    indexedNodeCheck I B node = nodeCheck I.toList B.toList node := by
  simp only [indexedNodeCheck, nodeCheck, indexedPrimitiveBounds_eq, Array.length_toList]
  rfl

theorem indexedCheckFrom_eq (I B : Array RatBounds) (nodes : List Node) :
    indexedCheckFrom I B nodes = checkFrom I.toList B.toList nodes := by
  induction nodes generalizing B with
  | nil => rfl
  | cons node ns ih =>
      simp only [indexedCheckFrom, checkFrom, indexedNodeCheck_eq, ih, Array.toList_push]

theorem indexedCheckGuard_eq (B : Array RatBounds) (g : NamedGuard) :
    indexedCheckGuard B g = checkGuard B.toList g := by
  simp only [indexedCheckGuard, checkGuard, Array.getElem?_toList]
  rfl

theorem indexedGraphCheck_eq (I : Array RatBounds) (nodes : List Node) (guards : List NamedGuard) :
    indexedGraphCheck I nodes guards = graphCheck I.toList nodes guards := by
  have hg : indexedCheckGuard (nodes.toArray.map Node.bounds) =
      checkGuard (nodes.map Node.bounds) := by
    funext g
    simpa only [Array.toList_map, List.toList_toArray] using
      indexedCheckGuard_eq (nodes.toArray.map Node.bounds) g
  rw [indexedGraphCheck, graphCheck, indexedCheckFrom_eq, hg]
  simp only [Array.all_toList]

theorem indexedGraphCheck_sound {I : Array RatBounds} {x : List ℝ} {nodes : List Node}
    {guards : List NamedGuard} (hI : List.Forall₂ Contains I.toList x)
    (h : indexedGraphCheck I nodes guards = true) :
    ∃ ys : List ℝ, evalGraph x nodes = some ys ∧
      List.Forall₂ (fun node y => Contains node.bounds y) nodes ys ∧
      ∀ g ∈ guards, ∃ y : ℝ, ys[g.node]? = some y ∧ guardHolds g.label y := by
  have hgraph : graphCheck I.toList nodes guards = true := by
    rw [← indexedGraphCheck_eq]
    exact h
  exact graphCheck_sound hI hgraph

end HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
