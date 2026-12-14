module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_2 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 2) = some [(v0 B P), (v1 B P)] := by
  have hs : (skeleton B P).take 2 = (skeleton B P).take 1 ++
      [(skeleton B P).getD 1 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, first_node B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_3 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 3) = some [(v0 B P), (v1 B P), (v2 B P)] := by
  have hs : (skeleton B P).take 3 = (skeleton B P).take 2 ++
      [(skeleton B P).getD 2 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_2 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_4 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 4) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P)] := by
  have hs : (skeleton B P).take 4 = (skeleton B P).take 3 ++
      [(skeleton B P).getD 3 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_3 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_5 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 5) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P)] := by
  have hs : (skeleton B P).take 5 = (skeleton B P).take 4 ++
      [(skeleton B P).getD 4 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_4 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_6 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 6) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P)] := by
  have hs : (skeleton B P).take 6 = (skeleton B P).take 5 ++
      [(skeleton B P).getD 5 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_5 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_7 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 7) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P)] := by
  have hs : (skeleton B P).take 7 = (skeleton B P).take 6 ++
      [(skeleton B P).getD 6 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_6 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_8 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 8) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P)] := by
  have hs : (skeleton B P).take 8 = (skeleton B P).take 7 ++
      [(skeleton B P).getD 7 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_7 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_9 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 9) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P)] := by
  have hs : (skeleton B P).take 9 = (skeleton B P).take 8 ++
      [(skeleton B P).getD 8 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_8 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_10 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 10) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P)] := by
  have hs : (skeleton B P).take 10 = (skeleton B P).take 9 ++
      [(skeleton B P).getD 9 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_9 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_11 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 11) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P)] := by
  have hs : (skeleton B P).take 11 = (skeleton B P).take 10 ++
      [(skeleton B P).getD 10 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_10 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_12 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 12) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P)] := by
  have hs : (skeleton B P).take 12 = (skeleton B P).take 11 ++
      [(skeleton B P).getD 11 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_11 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_13 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 13) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P)] := by
  have hs : (skeleton B P).take 13 = (skeleton B P).take 12 ++
      [(skeleton B P).getD 12 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_12 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_14 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 14) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P)] := by
  have hs : (skeleton B P).take 14 = (skeleton B P).take 13 ++
      [(skeleton B P).getD 13 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_13 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_15 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 15) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P)] := by
  have hs : (skeleton B P).take 15 = (skeleton B P).take 14 ++
      [(skeleton B P).getD 14 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_14 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_16 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 16) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P)] := by
  have hs : (skeleton B P).take 16 = (skeleton B P).take 15 ++
      [(skeleton B P).getD 15 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_15 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_17 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 17) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P)] := by
  have hs : (skeleton B P).take 17 = (skeleton B P).take 16 ++
      [(skeleton B P).getD 16 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_16 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_18 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 18) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P)] := by
  have hs : (skeleton B P).take 18 = (skeleton B P).take 17 ++
      [(skeleton B P).getD 17 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_17 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_19 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 19) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P)] := by
  have hs : (skeleton B P).take 19 = (skeleton B P).take 18 ++
      [(skeleton B P).getD 18 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_18 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_20 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 20) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P)] := by
  have hs : (skeleton B P).take 20 = (skeleton B P).take 19 ++
      [(skeleton B P).getD 19 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_19 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_21 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 21) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P)] := by
  have hs : (skeleton B P).take 21 = (skeleton B P).take 20 ++
      [(skeleton B P).getD 20 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_20 B P]
  rfl
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
