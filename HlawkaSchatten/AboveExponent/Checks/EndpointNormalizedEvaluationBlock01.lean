module
public import HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedValues541
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives
/-! Bounded exact real evaluation steps of the authentic normalized prefix. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
theorem prefix_0 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 0) = some ([] : List ℝ) := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_1 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 1) = some [v0 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 1 =
      EndpointFinal.Cell541V2.nodes.take 0 ++
        [EndpointFinal.Cell541V2.nodes.getD 0 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_0 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_2 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 2) = some [v0 p tau mu, v1 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 2 =
      EndpointFinal.Cell541V2.nodes.take 1 ++
        [EndpointFinal.Cell541V2.nodes.getD 1 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_1 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_3 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 3) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 3 =
      EndpointFinal.Cell541V2.nodes.take 2 ++
        [EndpointFinal.Cell541V2.nodes.getD 2 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_2 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_4 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 4) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 4 =
      EndpointFinal.Cell541V2.nodes.take 3 ++
        [EndpointFinal.Cell541V2.nodes.getD 3 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_3 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_5 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 5) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 5 =
      EndpointFinal.Cell541V2.nodes.take 4 ++
        [EndpointFinal.Cell541V2.nodes.getD 4 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_4 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_6 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 6) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 6 =
      EndpointFinal.Cell541V2.nodes.take 5 ++
        [EndpointFinal.Cell541V2.nodes.getD 5 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_5 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_7 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 7) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 7 =
      EndpointFinal.Cell541V2.nodes.take 6 ++
        [EndpointFinal.Cell541V2.nodes.getD 6 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_6 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_8 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 8) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 8 =
      EndpointFinal.Cell541V2.nodes.take 7 ++
        [EndpointFinal.Cell541V2.nodes.getD 7 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_7 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_9 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 9) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 9 =
      EndpointFinal.Cell541V2.nodes.take 8 ++
        [EndpointFinal.Cell541V2.nodes.getD 8 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_8 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_10 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 10) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 10 =
      EndpointFinal.Cell541V2.nodes.take 9 ++
        [EndpointFinal.Cell541V2.nodes.getD 9 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_9 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_11 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 11) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 11 =
      EndpointFinal.Cell541V2.nodes.take 10 ++
        [EndpointFinal.Cell541V2.nodes.getD 10 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_10 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_12 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 12) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 12 =
      EndpointFinal.Cell541V2.nodes.take 11 ++
        [EndpointFinal.Cell541V2.nodes.getD 11 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_11 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_13 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 13) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 13 =
      EndpointFinal.Cell541V2.nodes.take 12 ++
        [EndpointFinal.Cell541V2.nodes.getD 12 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_12 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_14 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 14) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 14 =
      EndpointFinal.Cell541V2.nodes.take 13 ++
        [EndpointFinal.Cell541V2.nodes.getD 13 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_13 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_15 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 15) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 15 =
      EndpointFinal.Cell541V2.nodes.take 14 ++
        [EndpointFinal.Cell541V2.nodes.getD 14 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_14 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_16 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 16) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 16 =
      EndpointFinal.Cell541V2.nodes.take 15 ++
        [EndpointFinal.Cell541V2.nodes.getD 15 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_15 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_17 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 17) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 17 =
      EndpointFinal.Cell541V2.nodes.take 16 ++
        [EndpointFinal.Cell541V2.nodes.getD 16 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_16 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_18 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 18) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 18 =
      EndpointFinal.Cell541V2.nodes.take 17 ++
        [EndpointFinal.Cell541V2.nodes.getD 17 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_17 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_19 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 19) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 19 =
      EndpointFinal.Cell541V2.nodes.take 18 ++
        [EndpointFinal.Cell541V2.nodes.getD 18 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_18 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_20 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 20) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 20 =
      EndpointFinal.Cell541V2.nodes.take 19 ++
        [EndpointFinal.Cell541V2.nodes.getD 19 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_19 p tau mu]
  rfl
end HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
