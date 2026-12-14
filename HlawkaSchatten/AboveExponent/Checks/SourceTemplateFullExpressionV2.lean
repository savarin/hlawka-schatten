module
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateExpressionCorrectness
/-! Exact expression-compiler correspondence, with the original evaluation order retained. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed SemanticAuxiliary

private theorem source_realPowerExpr_sim {data : TemplateData} {inputs : Array ℝ}
    (a q : SourceExpr)
    (ha : SourceSimulation data inputs (fun g v => argumentInRange g.nodes.size v)
      (compileExpr (graphBackend data) a) (compileExpr (realBackend data inputs) a))
    (hq : SourceSimulation data inputs (fun g v => argumentInRange g.nodes.size v)
      (compileExpr (graphBackend data) q) (compileExpr (realBackend data inputs) q)) :
    SourceSimulation data inputs (fun g v => argumentInRange g.nodes.size v)
      (compileExpr (graphBackend data) (.realPower a q))
      (compileExpr (realBackend data inputs) (.realPower a q)) := by
  intro graph real result graph' hstate hbuild
  change ((do let av ← compileExpr (graphBackend data) a; let ar ← sourceRef (graphBackend data) av; let v ← requireInterval (graphBackend data) ar; let qv ← compileExpr (graphBackend data) q; let qr ← argumentInterval (graphBackend data) qv; let value ← emitPower (graphBackend data) v qr; pure (Argument.ref value)) : Builder Argument) graph = some (result, graph') at hbuild
  obtain ⟨av,g1,h1,tail1⟩ := source_state_bind_some
    (compileExpr (graphBackend data) a) (fun av => do let ar ← sourceRef (graphBackend data) av; let v ← requireInterval (graphBackend data) ar; let qv ← compileExpr (graphBackend data) q; let qr ← argumentInterval (graphBackend data) qv; let value ← emitPower (graphBackend data) v qr; pure (Argument.ref value)) hbuild
  obtain ⟨ar,g2,h2,tail2⟩ := source_state_bind_some
    (sourceRef (graphBackend data) av) (fun ar => do let v ← requireInterval (graphBackend data) ar; let qv ← compileExpr (graphBackend data) q; let qr ← argumentInterval (graphBackend data) qv; let value ← emitPower (graphBackend data) v qr; pure (Argument.ref value)) tail1
  obtain ⟨v,g3,h3,tail3⟩ := source_state_bind_some
    (requireInterval (graphBackend data) ar) (fun v => do let qv ← compileExpr (graphBackend data) q; let qr ← argumentInterval (graphBackend data) qv; let value ← emitPower (graphBackend data) v qr; pure (Argument.ref value)) tail2
  obtain ⟨qv,g4,h4,tail4⟩ := source_state_bind_some
    (compileExpr (graphBackend data) q) (fun qv => do let qr ← argumentInterval (graphBackend data) qv; let value ← emitPower (graphBackend data) v qr; pure (Argument.ref value)) tail3
  obtain ⟨qr,g5,h5,tail5⟩ := source_state_bind_some
    (argumentInterval (graphBackend data) qv) (fun qr => do let value ← emitPower (graphBackend data) v qr; pure (Argument.ref value)) tail4
  obtain ⟨value,g6,h6,tail6⟩ := source_state_bind_some
    (emitPower (graphBackend data) v qr) (fun value => do pure (Argument.ref value)) tail5
  obtain ⟨hr, hg⟩ := source_state_pure_some (Argument.ref value) tail6
  subst result
  subst graph'
  obtain ⟨r1,hr1,hs1,hgrow1,hgood1⟩ := ha graph real av g1 hstate h1
  obtain ⟨r2,hr2,hs2,hgrow2,hgood2⟩ := source_sourceRef_real hs1 hgood1 h2
  obtain ⟨r3,hr3,hs3,hgrow3,hgood3⟩ := source_requireInterval_real hs2 hgood2 h3
  obtain ⟨r4,hr4,hs4,hgrow4,hgood4⟩ := hq g3 r3 qv g4 hs3 h4
  obtain ⟨r5,hr5,hs5,hgrow5,hgood5⟩ := source_argumentInterval_real hs4 hgood4 h5
  have hvg5 : v.node < g5.nodes.size := Nat.lt_of_lt_of_le hgood3 (Nat.le_trans hgrow4 hgrow5)
  obtain ⟨r6,hr6,hs6,hgrow6,hgood6⟩ := source_emitPower_real hs5 hvg5 hgood5 h6
  refine ⟨r6, ?_, hs6, ?_, hgood6⟩
  · change ((do let av ← compileExpr (realBackend data inputs) a; let ar ← sourceRef (realBackend data inputs) av; let v ← requireInterval (realBackend data inputs) ar; let qv ← compileExpr (realBackend data inputs) q; let qr ← argumentInterval (realBackend data inputs) qv; let value ← emitPower (realBackend data inputs) v qr; pure (Argument.ref value)) : RealBuilder Argument) real = some (Argument.ref value, r6)
    apply source_state_bind_of (compileExpr (realBackend data inputs) a) (fun av => do let ar ← sourceRef (realBackend data inputs) av; let v ← requireInterval (realBackend data inputs) ar; let qv ← compileExpr (realBackend data inputs) q; let qr ← argumentInterval (realBackend data inputs) qv; let value ← emitPower (realBackend data inputs) v qr; pure (Argument.ref value)) hr1
    apply source_state_bind_of (sourceRef (realBackend data inputs) av) (fun ar => do let v ← requireInterval (realBackend data inputs) ar; let qv ← compileExpr (realBackend data inputs) q; let qr ← argumentInterval (realBackend data inputs) qv; let value ← emitPower (realBackend data inputs) v qr; pure (Argument.ref value)) hr2
    apply source_state_bind_of (requireInterval (realBackend data inputs) ar) (fun v => do let qv ← compileExpr (realBackend data inputs) q; let qr ← argumentInterval (realBackend data inputs) qv; let value ← emitPower (realBackend data inputs) v qr; pure (Argument.ref value)) hr3
    apply source_state_bind_of (compileExpr (realBackend data inputs) q) (fun qv => do let qr ← argumentInterval (realBackend data inputs) qv; let value ← emitPower (realBackend data inputs) v qr; pure (Argument.ref value)) hr4
    apply source_state_bind_of (argumentInterval (realBackend data inputs) qv) (fun qr => do let value ← emitPower (realBackend data inputs) v qr; pure (Argument.ref value)) hr5
    exact source_state_bind_of (emitPower (realBackend data inputs) v qr) (fun value => do pure (Argument.ref value)) hr6 rfl
  · exact Nat.le_trans hgrow1 (Nat.le_trans hgrow2 (Nat.le_trans hgrow3
      (Nat.le_trans hgrow4 (Nat.le_trans hgrow5 hgrow6))))

/-- Every successful syntactically scoped source expression has the SAME real result/reference.
This theorem interprets the source program; it does not identify a chosen program with a target formula. -/
theorem compileExpr_real_correspondence {data : TemplateData} {inputs : Array ℝ}
    (expression : SourceExpr) : InputScoped inputs.size expression →
    SourceSimulation data inputs (fun g v => argumentInRange g.nodes.size v)
      (compileExpr (graphBackend data) expression)
      (compileExpr (realBackend data inputs) expression) := by
  induction expression with
  | ref v =>
      intro _
      have hsim : SourceSimulation data inputs (fun g w => w.node < g.nodes.size)
          (graphCheckedRef v) (realCheckedRef v) := by
        intro g r w g' hs hb
        exact source_graphCheckedRef_real hs hb
      simpa only [compileExpr, checkedRef, graphBackend, realBackend] using
        (source_ref_lift (graphCheckedRef v) (realCheckedRef v) hsim)
  | input i =>
      intro hscope
      by_cases hi : i < 3
      · have hsim : SourceSimulation data inputs (fun g w => w.node < g.nodes.size)
            (graphEmit data (.input i) .interval) (realEmit data inputs (.input i) .interval) := by
          intro g r w g' hs hb
          exact source_graphEmit_checked hs hb (by simpa [referencesCheck, references, InputScoped] using hscope)
        simpa only [compileExpr, if_pos hi, graphBackend, realBackend] using
          (source_ref_lift (graphEmit data (.input i) .interval)
            (realEmit data inputs (.input i) .interval) hsim)
      · simpa only [compileExpr, if_neg hi] using
          (source_failure_sim (fun g v => argumentInRange g.nodes.size v) :
            SourceSimulation data inputs (fun g v => argumentInRange g.nodes.size v)
              (graphBackend data).failure (realBackend data inputs).failure)
  | raw q =>
      intro _
      simpa only [compileExpr] using
        (source_pure_sim (fun g v => argumentInRange g.nodes.size v) (Argument.raw q)
          (by intro g; trivial) : SourceSimulation data inputs _ _ _)
  | literal q =>
      intro _
      have hsim : SourceSimulation data inputs (fun g w => w.node < g.nodes.size)
          (emitNumber (graphBackend data) q) (emitNumber (realBackend data inputs) q) := by
        intro g r w g' hs hb
        exact source_emitNumber_real hs hb
      simpa only [compileExpr] using
        (source_ref_lift (emitNumber (graphBackend data) q) (emitNumber (realBackend data inputs) q) hsim)
  | interval a ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (argumentInterval (graphBackend data)) (argumentInterval (realBackend data inputs))
        (by intro g r arg result g' hs hv hb; exact source_argumentInterval_real hs hv hb)
      simpa only [compileExpr] using hsim
  | lower a ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (unaryAction (graphBackend data) (.endpoint false))
        (unaryAction (realBackend data inputs) (.endpoint false))
        (by intro g r arg result g' hs hv hb; exact unaryAction_real_correspondence (.endpoint false) hs hv hb)
      simpa only [compileExpr, unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind, bind_assoc] using hsim
  | upper a ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (unaryAction (graphBackend data) (.endpoint true))
        (unaryAction (realBackend data inputs) (.endpoint true))
        (by intro g r arg result g' hs hv hb; exact unaryAction_real_correspondence (.endpoint true) hs hv hb)
      simpa only [compileExpr, unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind, bind_assoc] using hsim
  | negate a ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (unaryAction (graphBackend data) (.negate))
        (unaryAction (realBackend data inputs) (.negate))
        (by intro g r arg result g' hs hv hb; exact unaryAction_real_correspondence (.negate) hs hv hb)
      simpa only [compileExpr, unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind, bind_assoc] using hsim
  | square a ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (unaryAction (graphBackend data) (.square))
        (unaryAction (realBackend data inputs) (.square))
        (by intro g r arg result g' hs hv hb; exact unaryAction_real_correspondence (.square) hs hv hb)
      simpa only [compileExpr, unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind, bind_assoc] using hsim
  | natPower a n ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (unaryAction (graphBackend data) (.natPower n))
        (unaryAction (realBackend data inputs) (.natPower n))
        (by intro g r arg result g' hs hv hb; exact unaryAction_real_correspondence (.natPower n) hs hv hb)
      simpa only [compileExpr, unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind, bind_assoc] using hsim
  | rootHalf a ih =>
      intro hscope
      have hsim := source_compile_unary_real a (ih hscope)
        (unaryAction (graphBackend data) (.rootHalf))
        (unaryAction (realBackend data inputs) (.rootHalf))
        (by intro g r arg result g' hs hv hb; exact unaryAction_real_correspondence (.rootHalf) hs hv hb)
      simpa only [compileExpr, unaryAction, unaryRequire, UnaryCode.operation, UnaryCode.kind, bind_assoc] using hsim
  | add a b iha ihb =>
      intro hscope
      have hop : SourceBinarySimulation data inputs emitAdd emitAdd := by
        intro g r v w result g' hs hv hw hb
        exact source_emitAdd_real hs hv hw hb
      have hsim := source_compile_binary_real a b (iha hscope.1) (ihb hscope.2)
        (applyBinary (graphBackend data) emitAdd false)
        (applyBinary (realBackend data inputs) emitAdd false)
        (by intro g r v w result g' hs hv hw hb
            exact source_applyBinary_real emitAdd emitAdd hop false hs hv hw hb)
      simpa only [compileExpr] using hsim
  | sub a b iha ihb =>
      intro hscope
      have hop : SourceBinarySimulation data inputs emitSub emitSub := by
        intro g r v w result g' hs hv hw hb
        exact source_emitSub_real hs hv hw hb
      have hsim := source_compile_binary_real a b (iha hscope.1) (ihb hscope.2)
        (applyBinary (graphBackend data) emitSub false)
        (applyBinary (realBackend data inputs) emitSub false)
        (by intro g r v w result g' hs hv hw hb
            exact source_applyBinary_real emitSub emitSub hop false hs hv hw hb)
      simpa only [compileExpr] using hsim
  | mul a b iha ihb =>
      intro hscope
      have hop : SourceBinarySimulation data inputs emitMul emitMul := by
        intro g r v w result g' hs hv hw hb
        exact source_emitMul_real hs hv hw hb
      have hsim := source_compile_binary_real a b (iha hscope.1) (ihb hscope.2)
        (applyBinary (graphBackend data) emitMul true)
        (applyBinary (realBackend data inputs) emitMul true)
        (by intro g r v w result g' hs hv hw hb
            exact source_applyBinary_real emitMul emitMul hop true hs hv hw hb)
      simpa only [compileExpr] using hsim
  | divide a b iha ihb =>
      intro hscope
      have hop : SourceBinarySimulation data inputs emitDivide emitDivide := by
        intro g r v w result g' hs hv hw hb
        exact source_emitDivide_real hs hv hw hb
      have hsim := source_compile_binary_real a b (iha hscope.1) (ihb hscope.2)
        (applyBinary (graphBackend data) emitDivide false)
        (applyBinary (realBackend data inputs) emitDivide false)
        (by intro g r v w result g' hs hv hw hb
            exact source_applyBinary_real emitDivide emitDivide hop false hs hv hw hb)
      simpa only [compileExpr] using hsim
  | maximum a b iha ihb =>
      intro hscope
      have hop : SourceBinarySimulation data inputs emitMaximum emitMaximum := by
        intro g r v w result g' hs hv hw hb
        exact source_emitMaximum_real hs hv hw hb
      have hsim := source_compile_binary_real a b (iha hscope.1) (ihb hscope.2)
        (applyMethod (graphBackend data) emitMaximum)
        (applyMethod (realBackend data inputs) emitMaximum)
        (by intro g r v w result g' hs hv hw hb
            exact source_applyMethod_real emitMaximum emitMaximum hop hs hv hw hb)
      simpa only [compileExpr] using hsim
  | minimum a b iha ihb =>
      intro hscope
      have hop : SourceBinarySimulation data inputs emitMinimum emitMinimum := by
        intro g r v w result g' hs hv hw hb
        exact source_emitMinimum_real hs hv hw hb
      have hsim := source_compile_binary_real a b (iha hscope.1) (ihb hscope.2)
        (applyMethod (graphBackend data) emitMinimum)
        (applyMethod (realBackend data inputs) emitMinimum)
        (by intro g r v w result g' hs hv hw hb
            exact source_applyMethod_real emitMinimum emitMinimum hop hs hv hw hb)
      simpa only [compileExpr] using hsim
  | realPower a q iha ihq =>
      intro hscope
      exact source_realPowerExpr_sim a q (iha hscope.1) (ihq hscope.2)

end HlawkaSchatten.AboveExponent.Checks.SourceTemplate
