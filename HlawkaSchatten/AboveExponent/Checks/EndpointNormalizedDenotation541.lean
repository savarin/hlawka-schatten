module
public import HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedEvaluationBlock06
public import HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541V3
/-! Concrete normalized source-to-mathematical-model denotation, with no semantic oracle hypothesis. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate EndpointNormalizedModel541

def prefixIds : NormalizedRootIds := ⟨11,22,32,46,47,56,68,74,1,2,102⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem read_realValues (p tau mu : ℝ) :
    readRealNormalizedRoots (realValues p tau mu).toArray prefixIds =
      some (interpretedModel p tau mu) := by
  rfl

theorem normalized_source_denotation (p tau mu : ℝ) :
    ∃ real : RealState,
      runRealProgram sourceData #[p,tau,mu] normalizedEndpointProgram emptyRealState =
        some (prefixRoots, real) ∧
      SourceStateRelation sourceData #[p,tau,mu] prefixState real ∧
      readRealNormalizedRoots real.values prefixIds = some (normalizedModel p tau mu) := by
  have hscope : ProgramInputScoped (#[p,tau,mu] : Array ℝ).size normalizedEndpointProgram := by
    simpa using normalizedEndpointProgram_scoped
  obtain ⟨real,hrun,hrel⟩ := runGraphProgram_real_correspondence
    (inputs := #[p,tau,mu]) hscope compiled_normalized_prefix
  have heval := hrel
  rcases heval with ⟨_,_,_,_,_,_,_,heval⟩
  have heval' : evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 103) =
      some real.values.toList := by
    simpa [prefixState] using heval
  have hvalues : real.values.toList = realValues p tau mu :=
    (Option.some.inj ((eval_normalized_prefix p tau mu).symm.trans heval')).symm
  have harray : real.values = (realValues p tau mu).toArray := by
    simpa using congrArg List.toArray hvalues
  refine ⟨real,hrun,hrel,?_⟩
  rw [harray, read_realValues, normalized_model]
end HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
