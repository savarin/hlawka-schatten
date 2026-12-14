module
public import HlawkaSchatten.AboveExponent.Checks.SourceEncodingEquality
/-! Erasing only power witnesses preserves every real value, including bound endpoints. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate

def eraseWitness (node : Node) : Node := ⟨erasePowerWitnesses node.operation, node.bounds⟩

theorem evalNode_eraseWitness (inputs : List ℝ) (bounds : List RatBounds)
    (values : List ℝ) (operation : Operation) :
    evalNode inputs bounds values operation =
      evalNode inputs bounds values (erasePowerWitnesses operation) := by
  cases operation <;> rfl

theorem evalFrom_eraseWitness (inputs : List ℝ) (nodes : List Node) :
    ∀ (bounds : List RatBounds) (values : List ℝ),
      evalFrom inputs bounds values nodes =
        evalFrom inputs bounds values (nodes.map eraseWitness) := by
  induction nodes with
  | nil => intro bounds values; rfl
  | cons node rest ih =>
      intro bounds values
      simp only [List.map_cons, evalFrom, eraseWitness]
      rw [evalNode_eraseWitness inputs bounds values node.operation]
      cases hv : evalNode inputs bounds values (erasePowerWitnesses node.operation) with
      | none => rfl
      | some value => exact ih (bounds ++ [node.bounds]) (values ++ [value])

theorem evalGraph_eraseWitness (inputs : List ℝ) (nodes : List Node) :
    evalGraph inputs nodes = evalGraph inputs (nodes.map eraseWitness) :=
  evalFrom_eraseWitness inputs nodes [] []

def templateCheck (nodes reference : List Node) : Bool :=
  decide (nodes.map eraseWitness = reference)

theorem templateCheck_sound {nodes reference : List Node}
    (h : templateCheck nodes reference = true) (inputs : List ℝ) :
    evalGraph inputs nodes = evalGraph inputs reference := by
  have he : nodes.map eraseWitness = reference := of_decide_eq_true h
  exact (evalGraph_eraseWitness inputs nodes).trans (congrArg (evalGraph inputs) he)

end HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
