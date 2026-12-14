module
public import HlawkaSchatten.AboveExponent.Checks.SourceEncodingEquality
/-! Exact endpoint-free shape transport and closed prefix containment for actual arithmetic graphs. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate

def endpointFree : Operation → Bool
  | .endpoint _ _ => false
  | _ => true

def eraseNode (node : Node) : Node := ⟨erasePowerWitnesses node.operation, ⟨0,0⟩⟩

theorem evalNode_erase (inputs : List ℝ) (bounds bounds' : List RatBounds)
    (values : List ℝ) (operation : Operation) (hfree : endpointFree operation = true) :
    evalNode inputs bounds values operation =
      evalNode inputs bounds' values (erasePowerWitnesses operation) := by
  cases operation <;> try rfl
  simp [endpointFree] at hfree

theorem evalFrom_erase (inputs : List ℝ) (nodes : List Node) :
    ∀ (bounds bounds' : List RatBounds) (values : List ℝ),
      nodes.all (fun node => endpointFree node.operation) = true →
      evalFrom inputs bounds values nodes = evalFrom inputs bounds' values (nodes.map eraseNode) := by
  induction nodes with
  | nil => intro bounds bounds' values _; rfl
  | cons node rest ih =>
      intro bounds bounds' values hfree
      obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hfree
      simp only [List.map_cons, evalFrom, eraseNode]
      rw [evalNode_erase inputs bounds bounds' values node.operation hf]
      cases hv : evalNode inputs bounds' values (erasePowerWitnesses node.operation) with
      | none => rfl
      | some value =>
          exact ih (bounds ++ [node.bounds]) (bounds' ++ [⟨0,0⟩]) (values ++ [value]) hr

theorem evalGraph_erase (inputs : List ℝ) (nodes : List Node)
    (hfree : nodes.all (fun node => endpointFree node.operation) = true) :
    evalGraph inputs nodes = evalGraph inputs (nodes.map eraseNode) :=
  evalFrom_erase inputs nodes [] [] [] hfree

def shapeCheck (nodes reference : List Node) : Bool :=
  nodes.all (fun node => endpointFree node.operation) &&
    (reference.all (fun node => endpointFree node.operation) &&
      decide (nodes.map eraseNode = reference.map eraseNode))

theorem shapeCheck_sound {nodes reference : List Node} (h : shapeCheck nodes reference = true)
    (inputs : List ℝ) : evalGraph inputs nodes = evalGraph inputs reference := by
  obtain ⟨hn,hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,he⟩ := Bool.and_eq_true_iff.mp hr
  have he' : nodes.map eraseNode = reference.map eraseNode := of_decide_eq_true he
  exact (evalGraph_erase inputs nodes hn).trans
    ((congrArg (evalGraph inputs) he').trans (evalGraph_erase inputs reference hr).symm)

theorem evalFrom_extends (inputs : List ℝ) (nodes : List Node)
    {bounds : List RatBounds} {values ys : List ℝ}
    (h : evalFrom inputs bounds values nodes = some ys) :
    ∃ tail : List ℝ, ys = values ++ tail := by
  induction nodes generalizing bounds values with
  | nil =>
      have he : values = ys := Option.some.inj h
      exact ⟨[], by simpa using he.symm⟩
  | cons node rest ih =>
      cases hv : evalNode inputs bounds values node.operation with
      | none => simp [evalFrom, hv] at h
      | some value =>
          have ht : evalFrom inputs (bounds ++ [node.bounds]) (values ++ [value]) rest = some ys := by
            simpa [evalFrom, hv] using h
          obtain ⟨tail,htail⟩ := ih ht
          exact ⟨value :: tail, by simpa [List.append_assoc] using htail⟩

theorem evalGraph_prefix_extends {inputs : List ℝ} {nodes : List Node}
    {values ys : List ℝ} (n : ℕ)
    (hprefix : evalGraph inputs (nodes.take n) = some values)
    (hfull : evalGraph inputs nodes = some ys) :
    ∃ tail : List ℝ, ys = values ++ tail := by
  have h : evalFrom inputs [] [] (nodes.take n ++ nodes.drop n) = some ys := by
    simpa only [List.take_append_drop, evalGraph] using hfull
  rw [source_evalFrom_append] at h
  change evalFrom inputs [] [] (nodes.take n) = some values at hprefix
  rw [hprefix] at h
  simp only [Option.bind_some, List.nil_append] at h
  exact evalFrom_extends inputs (nodes.drop n) h

theorem prefix_containment {inputs : List ℝ} {nodes : List Node} {values ys : List ℝ}
    (n : ℕ) (hlen : values.length = n)
    (hprefix : evalGraph inputs (nodes.take n) = some values)
    (hfull : evalGraph inputs nodes = some ys)
    (hrel : List.Forall₂ (fun node value => Contains node.bounds value) nodes ys) :
    List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take n) values := by
  obtain ⟨tail,htail⟩ := evalGraph_prefix_extends n hprefix hfull
  have htake : ys.take n = values := by simp [htail, ← hlen]
  simpa only [htake] using List.forall₂_take n hrel

end HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
