module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialEvaluationBlock01
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_22 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 22) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P)] := by
  have hs : (skeleton B P).take 22 = (skeleton B P).take 21 ++
      [(skeleton B P).getD 21 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_21 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_23 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 23) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P)] := by
  have hs : (skeleton B P).take 23 = (skeleton B P).take 22 ++
      [(skeleton B P).getD 22 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_22 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_24 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 24) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P)] := by
  have hs : (skeleton B P).take 24 = (skeleton B P).take 23 ++
      [(skeleton B P).getD 23 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_23 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_25 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 25) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P)] := by
  have hs : (skeleton B P).take 25 = (skeleton B P).take 24 ++
      [(skeleton B P).getD 24 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_24 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_26 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 26) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P)] := by
  have hs : (skeleton B P).take 26 = (skeleton B P).take 25 ++
      [(skeleton B P).getD 25 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_25 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_27 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 27) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P)] := by
  have hs : (skeleton B P).take 27 = (skeleton B P).take 26 ++
      [(skeleton B P).getD 26 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_26 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_28 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 28) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P)] := by
  have hs : (skeleton B P).take 28 = (skeleton B P).take 27 ++
      [(skeleton B P).getD 27 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_27 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_29 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 29) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P)] := by
  have hs : (skeleton B P).take 29 = (skeleton B P).take 28 ++
      [(skeleton B P).getD 28 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_28 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_30 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 30) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P)] := by
  have hs : (skeleton B P).take 30 = (skeleton B P).take 29 ++
      [(skeleton B P).getD 29 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_29 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_31 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 31) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P)] := by
  have hs : (skeleton B P).take 31 = (skeleton B P).take 30 ++
      [(skeleton B P).getD 30 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_30 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_32 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 32) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P)] := by
  have hs : (skeleton B P).take 32 = (skeleton B P).take 31 ++
      [(skeleton B P).getD 31 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_31 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_33 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 33) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P)] := by
  have hs : (skeleton B P).take 33 = (skeleton B P).take 32 ++
      [(skeleton B P).getD 32 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_32 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_34 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 34) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P)] := by
  have hs : (skeleton B P).take 34 = (skeleton B P).take 33 ++
      [(skeleton B P).getD 33 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_33 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_35 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 35) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P)] := by
  have hs : (skeleton B P).take 35 = (skeleton B P).take 34 ++
      [(skeleton B P).getD 34 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_34 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_36 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 36) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P)] := by
  have hs : (skeleton B P).take 36 = (skeleton B P).take 35 ++
      [(skeleton B P).getD 35 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_35 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_37 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 37) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P)] := by
  have hs : (skeleton B P).take 37 = (skeleton B P).take 36 ++
      [(skeleton B P).getD 36 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_36 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_38 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 38) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P)] := by
  have hs : (skeleton B P).take 38 = (skeleton B P).take 37 ++
      [(skeleton B P).getD 37 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_37 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_39 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 39) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P)] := by
  have hs : (skeleton B P).take 39 = (skeleton B P).take 38 ++
      [(skeleton B P).getD 38 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_38 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_40 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 40) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P)] := by
  have hs : (skeleton B P).take 40 = (skeleton B P).take 39 ++
      [(skeleton B P).getD 39 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_39 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_41 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 41) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P)] := by
  have hs : (skeleton B P).take 41 = (skeleton B P).take 40 ++
      [(skeleton B P).getD 40 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_40 B P]
  rfl
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
