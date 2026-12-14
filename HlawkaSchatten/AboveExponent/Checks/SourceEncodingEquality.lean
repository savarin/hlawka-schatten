module
public import HlawkaSchatten.AboveExponent.Checks.EndpointSourceDefinitionsV2
/-! Constructive equality for exact source-compiler results; no native or external Boolean oracle. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SemanticAuxiliary SourceTemplate

deriving instance DecidableEq for FixedPowerWitness
deriving instance DecidableEq for Operation
deriving instance DecidableEq for Node
deriving instance DecidableEq for NamedGuard
deriving instance DecidableEq for AuxiliaryGuard
deriving instance DecidableEq for ValueRef
deriving instance DecidableEq for SourceExpr
deriving instance DecidableEq for NormalizedRoots
deriving instance DecidableEq for BuildState

theorem sourceCompilationCheck_iff (data : TemplateData) (program : SourceProgram NormalizedRoots)
    (roots : NormalizedRoots) (state : BuildState) :
    decide (runGraphProgram data program emptyBuildState = some (roots, state)) = true ↔
      runGraphProgram data program emptyBuildState = some (roots, state) := by
  exact decide_eq_true_iff
end HlawkaSchatten.AboveExponent.Checks
