module
public import HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedEvaluationBlock05
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives
/-! Bounded exact real evaluation steps of the authentic normalized prefix. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_101 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 101) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu, v100 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 101 =
      EndpointFinal.Cell541V2.nodes.take 100 ++
        [EndpointFinal.Cell541V2.nodes.getD 100 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_100 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_102 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 102) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu, v100 p tau mu, v101 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 102 =
      EndpointFinal.Cell541V2.nodes.take 101 ++
        [EndpointFinal.Cell541V2.nodes.getD 101 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_101 p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_103 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 103) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu, v100 p tau mu, v101 p tau mu, v102 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 103 =
      EndpointFinal.Cell541V2.nodes.take 102 ++
        [EndpointFinal.Cell541V2.nodes.getD 102 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_102 p tau mu]
  rfl
theorem eval_normalized_prefix (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 103) = some (realValues p tau mu) := by
  exact prefix_103 p tau mu
end HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
