module
public import HlawkaSchatten.AboveExponent.Checks.SourceEncodingEquality
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell541V2CheckedList
/-! Exact concrete compiler binding for the normalized prefix of final cell541. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph VaryingPowerTrace SourceTemplate

def sourceData : TemplateData where
  candidates := ((EndpointFinal.Cell541V2.nodes.take 103).map Node.bounds).toArray
  powers := ((EndpointFinal.Cell541V2.nodes.take 103).filterMap fun node =>
    match node.operation with
    | .realPower _ _ positive negative => some (positive, negative)
    | _ => none).toArray

def prefixRoots : NormalizedRoots := ⟨(.ref ⟨.interval, 11⟩), (.ref ⟨.interval, 22⟩), (.ref ⟨.interval, 32⟩), (.ref ⟨.interval, 46⟩), (.ref ⟨.interval, 47⟩), (.ref ⟨.interval, 56⟩), (.ref ⟨.interval, 68⟩), (.ref ⟨.interval, 74⟩), (.ref ⟨.interval, 1⟩), (.ref ⟨.interval, 2⟩), (.ref ⟨.interval, 102⟩)⟩

def prefixState : BuildState where
  nodes := (EndpointFinal.Cell541V2.nodes.take 103).toArray
  powerNext := 5
  named := EndpointFinal.Cell541V2.guards.take 13
  auxiliary := []

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compiled_normalized_prefix :
    runGraphProgram sourceData normalizedEndpointProgram emptyBuildState = some (prefixRoots, prefixState) := by
  decide +kernel

end HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
