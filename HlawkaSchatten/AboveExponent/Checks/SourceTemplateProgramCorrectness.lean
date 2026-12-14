module
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateFullExpressionV2
/-! Complete source-program simulation, preserving all literal references, labels and candidate bounds. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed SemanticAuxiliary

def ProgramInputScoped {α : Type} (n : ℕ) : SourceProgram α → Prop
  | .done _ | .failure => True
  | .store e next => InputScoped n e ∧ ∀ v, ProgramInputScoped n (next v)
  | .named _ e rest | .auxiliary _ e rest => InputScoped n e ∧ ProgramInputScoped n rest

theorem named_real_correspondence {data : TemplateData} {inputs : Array ℝ}
    (label : Fin 43) (e : SourceExpr) (hscope : InputScoped inputs.size e) :
    SourceSimulation data inputs (fun _ _ => True)
      (named (graphBackend data) label e) (named (realBackend data inputs) label e) := by
  intro graph real result graph' hstate hbuild
  cases result
  change ((do let arg ← compileExpr (graphBackend data) e
              let v ← sourceRef (graphBackend data) arg
              (graphBackend data).recordNamed label v) : Builder Unit)
    graph = some ((), graph') at hbuild
  obtain ⟨arg,g1,hfirst,htail⟩ := source_state_bind_some
    (compileExpr (graphBackend data) e)
    (fun arg => do let v ← sourceRef (graphBackend data) arg
                   (graphBackend data).recordNamed label v) hbuild
  obtain ⟨v,g2,hsecond,hrecord⟩ := source_state_bind_some
    (sourceRef (graphBackend data) arg)
    (fun v => (graphBackend data).recordNamed label v) htail
  obtain ⟨r1,hr1,hs1,hgrow1,hgood1⟩ :=
    compileExpr_real_correspondence e hscope graph real arg g1 hstate hfirst
  obtain ⟨r2,hr2,hs2,hgrow2,hgood2⟩ := source_sourceRef_real hs1 hgood1 hsecond
  obtain ⟨r3,hr3,hs3,hsize3⟩ := source_graphNamed_real label v hs2 hrecord
  refine ⟨r3, ?_, hs3, Nat.le_trans hgrow1 (Nat.le_trans hgrow2 hsize3.le), trivial⟩
  change ((do let arg ← compileExpr (realBackend data inputs) e
              let v ← sourceRef (realBackend data inputs) arg
              (realBackend data inputs).recordNamed label v) : RealBuilder Unit)
    real = some ((), r3)
  apply source_state_bind_of (compileExpr (realBackend data inputs) e)
    (fun arg => do let v ← sourceRef (realBackend data inputs) arg
                   (realBackend data inputs).recordNamed label v) hr1
  exact source_state_bind_of (sourceRef (realBackend data inputs) arg)
    (fun v => (realBackend data inputs).recordNamed label v) hr2 hr3

theorem auxiliary_real_correspondence {data : TemplateData} {inputs : Array ℝ}
    (tag : Fin 11) (e : SourceExpr) (hscope : InputScoped inputs.size e) :
    SourceSimulation data inputs (fun _ _ => True)
      (auxiliary (graphBackend data) tag e) (auxiliary (realBackend data inputs) tag e) := by
  intro graph real result graph' hstate hbuild
  cases result
  change ((do let arg ← compileExpr (graphBackend data) e
              let v ← sourceRef (graphBackend data) arg
              (graphBackend data).recordAuxiliary tag v) : Builder Unit)
    graph = some ((), graph') at hbuild
  obtain ⟨arg,g1,hfirst,htail⟩ := source_state_bind_some
    (compileExpr (graphBackend data) e)
    (fun arg => do let v ← sourceRef (graphBackend data) arg
                   (graphBackend data).recordAuxiliary tag v) hbuild
  obtain ⟨v,g2,hsecond,hrecord⟩ := source_state_bind_some
    (sourceRef (graphBackend data) arg)
    (fun v => (graphBackend data).recordAuxiliary tag v) htail
  obtain ⟨r1,hr1,hs1,hgrow1,hgood1⟩ :=
    compileExpr_real_correspondence e hscope graph real arg g1 hstate hfirst
  obtain ⟨r2,hr2,hs2,hgrow2,hgood2⟩ := source_sourceRef_real hs1 hgood1 hsecond
  obtain ⟨r3,hr3,hs3,hsize3⟩ := source_graphAuxiliary_real tag v hs2 hrecord
  refine ⟨r3, ?_, hs3, Nat.le_trans hgrow1 (Nat.le_trans hgrow2 hsize3.le), trivial⟩
  change ((do let arg ← compileExpr (realBackend data inputs) e
              let v ← sourceRef (realBackend data inputs) arg
              (realBackend data inputs).recordAuxiliary tag v) : RealBuilder Unit)
    real = some ((), r3)
  apply source_state_bind_of (compileExpr (realBackend data inputs) e)
    (fun arg => do let v ← sourceRef (realBackend data inputs) arg
                   (realBackend data inputs).recordAuxiliary tag v) hr1
  exact source_state_bind_of (sourceRef (realBackend data inputs) arg)
    (fun v => (realBackend data inputs).recordAuxiliary tag v) hr2 hr3

/-- A successful source program has identical real output and literal state metadata.
Input scope is syntactic, not an analytic or finite-check oracle. -/
theorem runSourceProgram_real_correspondence {α : Type} {data : TemplateData} {inputs : Array ℝ}
    (program : SourceProgram α) : ProgramInputScoped inputs.size program →
    SourceSimulation data inputs (fun _ _ => True)
      (runSourceProgram (graphBackend data) program)
      (runSourceProgram (realBackend data inputs) program) := by
  induction program with
  | done value =>
      intro _
      simpa only [runSourceProgram] using
        (source_pure_sim (fun _ _ => True) value (by intro g; trivial) :
          SourceSimulation data inputs _ _ _)
  | failure =>
      intro _
      simpa only [runSourceProgram] using
        (source_failure_sim (fun _ _ => True) : SourceSimulation data inputs _ _ _)
  | store e next ih =>
      intro hscope graph real result graph' hstate hbuild
      change ((do let arg ← compileExpr (graphBackend data) e
                  let v ← sourceRef (graphBackend data) arg
                  runSourceProgram (graphBackend data) (next v)) : Builder α)
        graph = some (result, graph') at hbuild
      obtain ⟨arg,g1,hfirst,htail⟩ := source_state_bind_some
        (compileExpr (graphBackend data) e)
        (fun arg => do let v ← sourceRef (graphBackend data) arg
                       runSourceProgram (graphBackend data) (next v)) hbuild
      obtain ⟨v,g2,hsecond,hrest⟩ := source_state_bind_some
        (sourceRef (graphBackend data) arg)
        (fun v => runSourceProgram (graphBackend data) (next v)) htail
      obtain ⟨r1,hr1,hs1,hgrow1,hgood1⟩ :=
        compileExpr_real_correspondence e hscope.1 graph real arg g1 hstate hfirst
      obtain ⟨r2,hr2,hs2,hgrow2,hgood2⟩ := source_sourceRef_real hs1 hgood1 hsecond
      obtain ⟨r3,hr3,hs3,hgrow3,_⟩ := ih v (hscope.2 v) g2 r2 result graph' hs2 hrest
      refine ⟨r3, ?_, hs3, Nat.le_trans hgrow1 (Nat.le_trans hgrow2 hgrow3), trivial⟩
      change ((do let arg ← compileExpr (realBackend data inputs) e
                  let v ← sourceRef (realBackend data inputs) arg
                  runSourceProgram (realBackend data inputs) (next v)) : RealBuilder α)
        real = some (result, r3)
      apply source_state_bind_of (compileExpr (realBackend data inputs) e)
        (fun arg => do let v ← sourceRef (realBackend data inputs) arg
                       runSourceProgram (realBackend data inputs) (next v)) hr1
      exact source_state_bind_of (sourceRef (realBackend data inputs) arg)
        (fun v => runSourceProgram (realBackend data inputs) (next v)) hr2 hr3
  | named label e rest ih =>
      intro hscope graph real result graph' hstate hbuild
      have hb : ((do named (graphBackend data) label e
                     runSourceProgram (graphBackend data) rest) : Builder α)
          graph = some (result, graph') := hbuild
      obtain ⟨unit,g1,hfirst,hrest⟩ := source_state_bind_some
        (named (graphBackend data) label e)
        (fun _ => runSourceProgram (graphBackend data) rest) hb
      obtain ⟨r1,hr1,hs1,hgrow1,_⟩ := named_real_correspondence label e hscope.1
        graph real unit g1 hstate hfirst
      obtain ⟨r2,hr2,hs2,hgrow2,_⟩ := ih hscope.2 g1 r1 result graph' hs1 hrest
      refine ⟨r2, ?_, hs2, Nat.le_trans hgrow1 hgrow2, trivial⟩
      exact source_state_bind_of (named (realBackend data inputs) label e)
        (fun _ => runSourceProgram (realBackend data inputs) rest) hr1 hr2
  | auxiliary tag e rest ih =>
      intro hscope graph real result graph' hstate hbuild
      have hb : ((do auxiliary (graphBackend data) tag e
                     runSourceProgram (graphBackend data) rest) : Builder α)
          graph = some (result, graph') := hbuild
      obtain ⟨unit,g1,hfirst,hrest⟩ := source_state_bind_some
        (auxiliary (graphBackend data) tag e)
        (fun _ => runSourceProgram (graphBackend data) rest) hb
      obtain ⟨r1,hr1,hs1,hgrow1,_⟩ := auxiliary_real_correspondence tag e hscope.1
        graph real unit g1 hstate hfirst
      obtain ⟨r2,hr2,hs2,hgrow2,_⟩ := ih hscope.2 g1 r1 result graph' hs1 hrest
      refine ⟨r2, ?_, hs2, Nat.le_trans hgrow1 hgrow2, trivial⟩
      exact source_state_bind_of (auxiliary (realBackend data inputs) tag e)
        (fun _ => runSourceProgram (realBackend data inputs) rest) hr1 hr2

theorem empty_source_state_relation (data : TemplateData) (inputs : Array ℝ) :
    SourceStateRelation data inputs emptyBuildState emptyRealState := by
  simp [SourceStateRelation, emptyBuildState, emptyRealState, evalGraph, evalFrom]

/-- This is a compiler-to-real bridge, with the compiled source itself still to be pinned. -/
theorem runGraphProgram_real_correspondence {α : Type} {data : TemplateData} {inputs : Array ℝ}
    {program : SourceProgram α} {result : α} {graph : BuildState}
    (hscope : ProgramInputScoped inputs.size program)
    (hbuild : runGraphProgram data program emptyBuildState = some (result, graph)) :
    ∃ real : RealState, runRealProgram data inputs program emptyRealState = some (result, real) ∧
      SourceStateRelation data inputs graph real := by
  obtain ⟨real,hrun,hrel,_,_⟩ := runSourceProgram_real_correspondence program hscope
    emptyBuildState emptyRealState result graph (empty_source_state_relation data inputs) hbuild
  exact ⟨real, hrun, hrel⟩

end HlawkaSchatten.AboveExponent.Checks.SourceTemplate
