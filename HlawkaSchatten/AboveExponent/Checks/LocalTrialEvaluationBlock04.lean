module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialEvaluationBlock03
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_62 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 62) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P)] := by
  have hs : (skeleton B P).take 62 = (skeleton B P).take 61 ++
      [(skeleton B P).getD 61 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_61 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_63 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 63) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P)] := by
  have hs : (skeleton B P).take 63 = (skeleton B P).take 62 ++
      [(skeleton B P).getD 62 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_62 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_64 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 64) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P)] := by
  have hs : (skeleton B P).take 64 = (skeleton B P).take 63 ++
      [(skeleton B P).getD 63 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_63 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_65 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 65) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P)] := by
  have hs : (skeleton B P).take 65 = (skeleton B P).take 64 ++
      [(skeleton B P).getD 64 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_64 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_66 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 66) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P)] := by
  have hs : (skeleton B P).take 66 = (skeleton B P).take 65 ++
      [(skeleton B P).getD 65 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_65 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_67 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 67) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P)] := by
  have hs : (skeleton B P).take 67 = (skeleton B P).take 66 ++
      [(skeleton B P).getD 66 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_66 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_68 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 68) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P)] := by
  have hs : (skeleton B P).take 68 = (skeleton B P).take 67 ++
      [(skeleton B P).getD 67 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_67 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_69 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 69) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P)] := by
  have hs : (skeleton B P).take 69 = (skeleton B P).take 68 ++
      [(skeleton B P).getD 68 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_68 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_70 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 70) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P)] := by
  have hs : (skeleton B P).take 70 = (skeleton B P).take 69 ++
      [(skeleton B P).getD 69 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_69 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_71 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 71) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P)] := by
  have hs : (skeleton B P).take 71 = (skeleton B P).take 70 ++
      [(skeleton B P).getD 70 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_70 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_72 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 72) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P)] := by
  have hs : (skeleton B P).take 72 = (skeleton B P).take 71 ++
      [(skeleton B P).getD 71 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_71 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_73 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 73) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P)] := by
  have hs : (skeleton B P).take 73 = (skeleton B P).take 72 ++
      [(skeleton B P).getD 72 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_72 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_74 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 74) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P)] := by
  have hs : (skeleton B P).take 74 = (skeleton B P).take 73 ++
      [(skeleton B P).getD 73 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_73 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_75 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 75) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P)] := by
  have hs : (skeleton B P).take 75 = (skeleton B P).take 74 ++
      [(skeleton B P).getD 74 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_74 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_76 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 76) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P)] := by
  have hs : (skeleton B P).take 76 = (skeleton B P).take 75 ++
      [(skeleton B P).getD 75 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_75 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_77 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 77) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P)] := by
  have hs : (skeleton B P).take 77 = (skeleton B P).take 76 ++
      [(skeleton B P).getD 76 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_76 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_78 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 78) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P)] := by
  have hs : (skeleton B P).take 78 = (skeleton B P).take 77 ++
      [(skeleton B P).getD 77 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_77 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_79 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 79) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P)] := by
  have hs : (skeleton B P).take 79 = (skeleton B P).take 78 ++
      [(skeleton B P).getD 78 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_78 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_80 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 80) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P)] := by
  have hs : (skeleton B P).take 80 = (skeleton B P).take 79 ++
      [(skeleton B P).getD 79 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_79 B P]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_81 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 81) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P)] := by
  have hs : (skeleton B P).take 81 = (skeleton B P).take 80 ++
      [(skeleton B P).getD 80 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_80 B P]
  rfl
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
