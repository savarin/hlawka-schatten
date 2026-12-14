module
public import HlawkaSchatten.AboveExponent.Checks.EndpointSourceDefinitionsV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell541V2CheckedList
/-! Exact real denotation of the authentic normalized prefix and its explicit normalized model. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
noncomputable def v0 (p tau mu : ℝ) : ℝ := p
noncomputable def v1 (p tau mu : ℝ) : ℝ := tau
noncomputable def v2 (p tau mu : ℝ) : ℝ := mu
noncomputable def v3 (p tau mu : ℝ) : ℝ := ((3 : ℚ) : ℝ)
noncomputable def v4 (p tau mu : ℝ) : ℝ := (v3 p tau mu)
noncomputable def v5 (p tau mu : ℝ) : ℝ := ((-1 : ℚ) : ℝ)
noncomputable def v6 (p tau mu : ℝ) : ℝ := (v5 p tau mu)
noncomputable def v7 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v8 (p tau mu : ℝ) : ℝ := (v7 p tau mu)
noncomputable def v9 (p tau mu : ℝ) : ℝ := (v8 p tau mu) / (v0 p tau mu)
noncomputable def v10 (p tau mu : ℝ) : ℝ := (v6 p tau mu) * (v9 p tau mu)
noncomputable def v11 (p tau mu : ℝ) : ℝ := (v4 p tau mu) ^ (v10 p tau mu)
noncomputable def v12 (p tau mu : ℝ) : ℝ := (v1 p tau mu) ^ (v0 p tau mu)
noncomputable def v13 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v14 (p tau mu : ℝ) : ℝ := (v13 p tau mu)
noncomputable def v15 (p tau mu : ℝ) : ℝ := (v14 p tau mu) + (v12 p tau mu)
noncomputable def v16 (p tau mu : ℝ) : ℝ := ((-1 : ℚ) : ℝ)
noncomputable def v17 (p tau mu : ℝ) : ℝ := (v16 p tau mu)
noncomputable def v18 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v19 (p tau mu : ℝ) : ℝ := (v18 p tau mu)
noncomputable def v20 (p tau mu : ℝ) : ℝ := (v19 p tau mu) / (v0 p tau mu)
noncomputable def v21 (p tau mu : ℝ) : ℝ := (v17 p tau mu) * (v20 p tau mu)
noncomputable def v22 (p tau mu : ℝ) : ℝ := (v15 p tau mu) ^ (v21 p tau mu)
noncomputable def v23 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v24 (p tau mu : ℝ) : ℝ := (v23 p tau mu)
noncomputable def v25 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)
noncomputable def v26 (p tau mu : ℝ) : ℝ := (v24 p tau mu) + (v25 p tau mu)
noncomputable def v27 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v28 (p tau mu : ℝ) : ℝ := (v27 p tau mu)
noncomputable def v29 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v30 (p tau mu : ℝ) : ℝ := (v29 p tau mu)
noncomputable def v31 (p tau mu : ℝ) : ℝ := (v30 p tau mu) / (v28 p tau mu)
noncomputable def v32 (p tau mu : ℝ) : ℝ := (v26 p tau mu) * (v31 p tau mu)
noncomputable def v33 (p tau mu : ℝ) : ℝ := (v32 p tau mu) ^ (v0 p tau mu)
noncomputable def v34 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v35 (p tau mu : ℝ) : ℝ := (v34 p tau mu)
noncomputable def v36 (p tau mu : ℝ) : ℝ := (v35 p tau mu) * (v33 p tau mu)
noncomputable def v37 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v38 (p tau mu : ℝ) : ℝ := (v37 p tau mu)
noncomputable def v39 (p tau mu : ℝ) : ℝ := (v38 p tau mu) + (v36 p tau mu)
noncomputable def v40 (p tau mu : ℝ) : ℝ := ((-1 : ℚ) : ℝ)
noncomputable def v41 (p tau mu : ℝ) : ℝ := (v40 p tau mu)
noncomputable def v42 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v43 (p tau mu : ℝ) : ℝ := (v42 p tau mu)
noncomputable def v44 (p tau mu : ℝ) : ℝ := (v43 p tau mu) / (v0 p tau mu)
noncomputable def v45 (p tau mu : ℝ) : ℝ := (v41 p tau mu) * (v44 p tau mu)
noncomputable def v46 (p tau mu : ℝ) : ℝ := (v39 p tau mu) ^ (v45 p tau mu)
noncomputable def v47 (p tau mu : ℝ) : ℝ := (v1 p tau mu) * (v22 p tau mu)
noncomputable def v48 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v49 (p tau mu : ℝ) : ℝ := (v48 p tau mu)
noncomputable def v50 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)
noncomputable def v51 (p tau mu : ℝ) : ℝ := (v49 p tau mu) + (v50 p tau mu)
noncomputable def v52 (p tau mu : ℝ) : ℝ := (v51 p tau mu) * (v22 p tau mu)
noncomputable def v53 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v54 (p tau mu : ℝ) : ℝ := (v53 p tau mu)
noncomputable def v55 (p tau mu : ℝ) : ℝ := (v54 p tau mu) / (v52 p tau mu)
noncomputable def v56 (p tau mu : ℝ) : ℝ := (v11 p tau mu) * (v55 p tau mu)
noncomputable def v57 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v58 (p tau mu : ℝ) : ℝ := (v57 p tau mu)
noncomputable def v59 (p tau mu : ℝ) : ℝ := (v58 p tau mu) * (v11 p tau mu)
noncomputable def v60 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v61 (p tau mu : ℝ) : ℝ := (v60 p tau mu)
noncomputable def v62 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)
noncomputable def v63 (p tau mu : ℝ) : ℝ := (v61 p tau mu) + (v62 p tau mu)
noncomputable def v64 (p tau mu : ℝ) : ℝ := (v63 p tau mu) * (v46 p tau mu)
noncomputable def v65 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v66 (p tau mu : ℝ) : ℝ := (v65 p tau mu)
noncomputable def v67 (p tau mu : ℝ) : ℝ := (v66 p tau mu) / (v64 p tau mu)
noncomputable def v68 (p tau mu : ℝ) : ℝ := (v59 p tau mu) * (v67 p tau mu)
noncomputable def v69 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v70 (p tau mu : ℝ) : ℝ := (v69 p tau mu)
noncomputable def v71 (p tau mu : ℝ) : ℝ := (v70 p tau mu) * (v32 p tau mu)
noncomputable def v72 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v73 (p tau mu : ℝ) : ℝ := (v72 p tau mu)
noncomputable def v74 (p tau mu : ℝ) : ℝ := (v73 p tau mu) + (v71 p tau mu)
noncomputable def v75 (p tau mu : ℝ) : ℝ := ((7/10 : ℚ) : ℝ)
noncomputable def v76 (p tau mu : ℝ) : ℝ := (v75 p tau mu)
noncomputable def v77 (p tau mu : ℝ) : ℝ := -(v76 p tau mu)
noncomputable def v78 (p tau mu : ℝ) : ℝ := (v1 p tau mu) + (v77 p tau mu)
noncomputable def v79 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v80 (p tau mu : ℝ) : ℝ := (v79 p tau mu)
noncomputable def v81 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)
noncomputable def v82 (p tau mu : ℝ) : ℝ := (v80 p tau mu) + (v81 p tau mu)
noncomputable def v83 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v84 (p tau mu : ℝ) : ℝ := (v83 p tau mu)
noncomputable def v85 (p tau mu : ℝ) : ℝ := -(v46 p tau mu)
noncomputable def v86 (p tau mu : ℝ) : ℝ := (v84 p tau mu) + (v85 p tau mu)
noncomputable def v87 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v88 (p tau mu : ℝ) : ℝ := (v87 p tau mu)
noncomputable def v89 (p tau mu : ℝ) : ℝ := -(v11 p tau mu)
noncomputable def v90 (p tau mu : ℝ) : ℝ := (v88 p tau mu) + (v89 p tau mu)
noncomputable def v91 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v92 (p tau mu : ℝ) : ℝ := (v91 p tau mu)
noncomputable def v93 (p tau mu : ℝ) : ℝ := -(v22 p tau mu)
noncomputable def v94 (p tau mu : ℝ) : ℝ := (v92 p tau mu) + (v93 p tau mu)
noncomputable def v95 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def v96 (p tau mu : ℝ) : ℝ := (v95 p tau mu)
noncomputable def v97 (p tau mu : ℝ) : ℝ := -(v47 p tau mu)
noncomputable def v98 (p tau mu : ℝ) : ℝ := (v96 p tau mu) + (v97 p tau mu)
noncomputable def v99 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def v100 (p tau mu : ℝ) : ℝ := (v99 p tau mu)
noncomputable def v101 (p tau mu : ℝ) : ℝ := -(v2 p tau mu)
noncomputable def v102 (p tau mu : ℝ) : ℝ := (v100 p tau mu) + (v101 p tau mu)
noncomputable def realValues (p tau mu : ℝ) : List ℝ := [
  v0 p tau mu,
  v1 p tau mu,
  v2 p tau mu,
  v3 p tau mu,
  v4 p tau mu,
  v5 p tau mu,
  v6 p tau mu,
  v7 p tau mu,
  v8 p tau mu,
  v9 p tau mu,
  v10 p tau mu,
  v11 p tau mu,
  v12 p tau mu,
  v13 p tau mu,
  v14 p tau mu,
  v15 p tau mu,
  v16 p tau mu,
  v17 p tau mu,
  v18 p tau mu,
  v19 p tau mu,
  v20 p tau mu,
  v21 p tau mu,
  v22 p tau mu,
  v23 p tau mu,
  v24 p tau mu,
  v25 p tau mu,
  v26 p tau mu,
  v27 p tau mu,
  v28 p tau mu,
  v29 p tau mu,
  v30 p tau mu,
  v31 p tau mu,
  v32 p tau mu,
  v33 p tau mu,
  v34 p tau mu,
  v35 p tau mu,
  v36 p tau mu,
  v37 p tau mu,
  v38 p tau mu,
  v39 p tau mu,
  v40 p tau mu,
  v41 p tau mu,
  v42 p tau mu,
  v43 p tau mu,
  v44 p tau mu,
  v45 p tau mu,
  v46 p tau mu,
  v47 p tau mu,
  v48 p tau mu,
  v49 p tau mu,
  v50 p tau mu,
  v51 p tau mu,
  v52 p tau mu,
  v53 p tau mu,
  v54 p tau mu,
  v55 p tau mu,
  v56 p tau mu,
  v57 p tau mu,
  v58 p tau mu,
  v59 p tau mu,
  v60 p tau mu,
  v61 p tau mu,
  v62 p tau mu,
  v63 p tau mu,
  v64 p tau mu,
  v65 p tau mu,
  v66 p tau mu,
  v67 p tau mu,
  v68 p tau mu,
  v69 p tau mu,
  v70 p tau mu,
  v71 p tau mu,
  v72 p tau mu,
  v73 p tau mu,
  v74 p tau mu,
  v75 p tau mu,
  v76 p tau mu,
  v77 p tau mu,
  v78 p tau mu,
  v79 p tau mu,
  v80 p tau mu,
  v81 p tau mu,
  v82 p tau mu,
  v83 p tau mu,
  v84 p tau mu,
  v85 p tau mu,
  v86 p tau mu,
  v87 p tau mu,
  v88 p tau mu,
  v89 p tau mu,
  v90 p tau mu,
  v91 p tau mu,
  v92 p tau mu,
  v93 p tau mu,
  v94 p tau mu,
  v95 p tau mu,
  v96 p tau mu,
  v97 p tau mu,
  v98 p tau mu,
  v99 p tau mu,
  v100 p tau mu,
  v101 p tau mu,
  v102 p tau mu]
noncomputable def interpretedModel (p tau mu : ℝ) : RealNormalizedRoots :=
  ⟨v11 p tau mu, v22 p tau mu, v32 p tau mu, v46 p tau mu, v47 p tau mu, v56 p tau mu, v68 p tau mu, v74 p tau mu, v1 p tau mu, v2 p tau mu, v102 p tau mu⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem normalized_model (p tau mu : ℝ) :
    interpretedModel p tau mu = normalizedModel p tau mu := by
  dsimp only [interpretedModel, normalizedModel]
  congr 1 <;> norm_num [
v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v99, v100, v101, v102,
    div_eq_mul_inv, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
end HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
