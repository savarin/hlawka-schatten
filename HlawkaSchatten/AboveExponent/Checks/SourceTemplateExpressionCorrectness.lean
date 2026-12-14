module

public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives

/-! Exact source input scope and unary instruction correspondence. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed SemanticAuxiliary

def InputScoped (n : ℕ) : SourceExpr → Prop
  | .ref _ | .raw _ | .literal _ => True
  | .input i => i < n
  | .interval a | .lower a | .upper a | .negate a | .square a | .natPower a _ | .rootHalf a => InputScoped n a
  | .add a b | .sub a b | .mul a b | .divide a b | .realPower a b | .maximum a b | .minimum a b =>
      InputScoped n a ∧ InputScoped n b

inductive UnaryCode where
  | endpoint (upper : Bool)
  | negate
  | square
  | natPower (n : ℕ)
  | rootHalf

def UnaryCode.operation : UnaryCode → ℕ → Operation
  | .endpoint upper, i => .endpoint i upper
  | .negate, i => .negate i
  | .square, i => .square i
  | .natPower n, i => .natPower i n
  | .rootHalf, i => .rootHalf i

def UnaryCode.kind : UnaryCode → ValueKind
  | .endpoint _ | .natPower _ => .scalar
  | _ => .interval

def unaryRequire {M : Type → Type} [Monad M] (backend : Backend M)
    (code : UnaryCode) (v : ValueRef) : M ValueRef :=
  match code with
  | .natPower _ => requireScalar backend v
  | _ => requireInterval backend v

def unaryAction {M : Type → Type} [Monad M] (backend : Backend M)
    (code : UnaryCode) (argument : Argument) : M ValueRef := do
  let v ← sourceRef backend argument
  let w ← unaryRequire backend code v
  backend.emit (code.operation w.node) code.kind

theorem unaryAction_real_correspondence {data : TemplateData} {inputs : Array ℝ}
    (code : UnaryCode) {graph graph' : BuildState} {real : RealState}
    {argument : Argument} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hvalid : argumentInRange graph.nodes.size argument)
    (hbuild : unaryAction (graphBackend data) code argument graph = some (result, graph')) :
    ∃ real' : RealState,
      unaryAction (realBackend data inputs) code argument real = some (result, real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases code with
  | endpoint upper =>
      have hr := source_checkedUnary_real
        (requireInterval (graphBackend data)) (requireInterval (realBackend data inputs))
        (by intro g r v result g' hs hv hb; exact source_requireInterval_real hs hv hb)
        (fun i => Operation.endpoint i upper) ValueKind.scalar
        (by intro n i hi; simp [referencesCheck, references, hi]) hstate hvalid
        (by simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hbuild)
      simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hr
  | negate =>
      have hr := source_checkedUnary_real
        (requireInterval (graphBackend data)) (requireInterval (realBackend data inputs))
        (by intro g r v result g' hs hv hb; exact source_requireInterval_real hs hv hb)
        Operation.negate ValueKind.interval
        (by intro n i hi; simp [referencesCheck, references, hi]) hstate hvalid
        (by simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hbuild)
      simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hr
  | square =>
      have hr := source_checkedUnary_real
        (requireInterval (graphBackend data)) (requireInterval (realBackend data inputs))
        (by intro g r v result g' hs hv hb; exact source_requireInterval_real hs hv hb)
        Operation.square ValueKind.interval
        (by intro n i hi; simp [referencesCheck, references, hi]) hstate hvalid
        (by simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hbuild)
      simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hr
  | natPower n =>
      have hr := source_checkedUnary_real
        (requireScalar (graphBackend data)) (requireScalar (realBackend data inputs))
        (by intro g r v result g' hs hv hb; exact source_requireScalar_real hs hv hb)
        (fun i => Operation.natPower i n) ValueKind.scalar
        (by intro n i hi; simp [referencesCheck, references, hi]) hstate hvalid
        (by simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hbuild)
      simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hr
  | rootHalf =>
      have hr := source_checkedUnary_real
        (requireInterval (graphBackend data)) (requireInterval (realBackend data inputs))
        (by intro g r v result g' hs hv hb; exact source_requireInterval_real hs hv hb)
        Operation.rootHalf ValueKind.interval
        (by intro n i hi; simp [referencesCheck, references, hi]) hstate hvalid
        (by simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hbuild)
      simpa only [unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind] using hr

end HlawkaSchatten.AboveExponent.Checks.SourceTemplate
