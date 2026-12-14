module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
public import Mathlib.Tactic.Ring
/-! Actual endpoint norms, coordinates and all four signed tests from the original local-trial graph. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def lo (B : Fin 257 → RatBounds) (i : Fin 257) : ℝ := (B i).lo
def hi (B : Fin 257 → RatBounds) (i : Fin 257) : ℝ := (B i).hi
noncomputable def gammaLo (B : Fin 257 → RatBounds) : ℝ := lo B 4 / 3
noncomputable def gammaHi (B : Fin 257 → RatBounds) : ℝ := hi B 12 / 3
noncomputable def lowerLine (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=
  (2-(P.l:ℝ))*(lo B 26+lo B 79*((P.B:ℝ)-(P.A:ℝ)))+
    (P.l:ℝ)*gammaLo B*(2-(P.B:ℝ))-2*hi B 68
noncomputable def leftSlope (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=
  (P.l:ℝ)*gammaLo B-(2-(P.l:ℝ))*hi B 90-2*hi B 112
noncomputable def upperValue (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=
  2*lo B 53-(2-(P.u:ℝ))*hi B 38-(P.u:ℝ)*gammaHi B*(2-(P.A:ℝ))
noncomputable def rightSlope (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=
  (2-(P.u:ℝ))*lo B 214+2*lo B 236-(P.u:ℝ)*gammaHi B
theorem model_4 (B : Fin 257 → RatBounds) (P : Parameters) :
    v4 B P = (3:ℝ)^(1/(P.E:ℝ)) := by
  norm_num [v4, v3, v2, v1, v0, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_7 (B : Fin 257 → RatBounds) (P : Parameters) :
    v7 B P = gammaLo B := by
  norm_num [v7, v6, v5, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_12 (B : Fin 257 → RatBounds) (P : Parameters) :
    v12 B P = (3:ℝ)^(1/(P.e:ℝ)) := by
  norm_num [v12, v11, v10, v9, v8, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_15 (B : Fin 257 → RatBounds) (P : Parameters) :
    v15 B P = gammaHi B := by
  norm_num [v15, v14, v13, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_26 (B : Fin 257 → RatBounds) (P : Parameters) :
    v26 B P = trialNorm 2 1 (P.A:ℝ) (P.E:ℝ) := by
  norm_num [v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_38 (B : Fin 257 → RatBounds) (P : Parameters) :
    v38 B P = trialNorm 2 1 (P.A:ℝ) (P.e:ℝ) := by
  norm_num [v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_53 (B : Fin 257 → RatBounds) (P : Parameters) :
    v53 B P = trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.E:ℝ) := by
  norm_num [v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v40, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_68 (B : Fin 257 → RatBounds) (P : Parameters) :
    v68 B P = trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.e:ℝ) := by
  norm_num [v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v58, v57, v56, v55, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_79 (B : Fin 257 → RatBounds) (P : Parameters) :
    v79 B P = ((P.A:ℝ)/hi B 38)^((P.E:ℝ)-1) := by
  norm_num [v79, v78, v77, v76, v75, v74, v73, v72, v71, v70, v39, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_90 (B : Fin 257 → RatBounds) (P : Parameters) :
    v90 B P = ((P.A:ℝ)/lo B 26)^((P.e:ℝ)-1) := by
  norm_num [v90, v89, v88, v87, v86, v85, v84, v83, v82, v81, v27, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_101 (B : Fin 257 → RatBounds) (P : Parameters) :
    v101 B P = (((1-(P.A:ℝ))/2)/hi B 68)^((P.E:ℝ)-1) := by
  norm_num [v101, v100, v99, v98, v97, v96, v95, v94, v93, v92, v69, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_112 (B : Fin 257 → RatBounds) (P : Parameters) :
    v112 B P = (((1-(P.A:ℝ))/2)/lo B 53)^((P.e:ℝ)-1) := by
  norm_num [v112, v111, v110, v109, v108, v107, v106, v105, v104, v103, v54, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_131 (B : Fin 257 → RatBounds) (P : Parameters) :
    v131 B P = lowerLine B P := by
  norm_num [v131, v130, v129, v128, v127, v126, v125, v124, v123, v122, v121, v120, v119, v118, v117, v116, v114, v80, v69, v27, v7, v6, v5, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_139 (B : Fin 257 → RatBounds) (P : Parameters) :
    v139 B P = leftSlope B P := by
  norm_num [v139, v138, v137, v136, v135, v134, v133, v132, v114, v113, v91, v7, v6, v5, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_150 (B : Fin 257 → RatBounds) (P : Parameters) :
    v150 B P = upperValue B P := by
  norm_num [v150, v149, v148, v147, v146, v145, v144, v143, v142, v141, v140, v116, v115, v54, v39, v15, v14, v13, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_161 (B : Fin 257 → RatBounds) (P : Parameters) :
    v161 B P = trialNorm 2 1 (P.B:ℝ) (P.E:ℝ) := by
  norm_num [v161, v160, v159, v158, v157, v156, v155, v154, v153, v152, v151, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_173 (B : Fin 257 → RatBounds) (P : Parameters) :
    v173 B P = trialNorm 2 1 (P.B:ℝ) (P.e:ℝ) := by
  norm_num [v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_188 (B : Fin 257 → RatBounds) (P : Parameters) :
    v188 B P = trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.E:ℝ) := by
  norm_num [v188, v187, v186, v185, v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_203 (B : Fin 257 → RatBounds) (P : Parameters) :
    v203 B P = trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.e:ℝ) := by
  norm_num [v203, v202, v201, v200, v199, v198, v197, v196, v195, v194, v193, v192, v191, v190, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_214 (B : Fin 257 → RatBounds) (P : Parameters) :
    v214 B P = ((P.B:ℝ)/hi B 173)^((P.E:ℝ)-1) := by
  norm_num [v214, v213, v212, v211, v210, v209, v208, v207, v206, v205, v174, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_225 (B : Fin 257 → RatBounds) (P : Parameters) :
    v225 B P = ((P.B:ℝ)/lo B 161)^((P.e:ℝ)-1) := by
  norm_num [v225, v224, v223, v222, v221, v220, v219, v218, v217, v216, v162, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_236 (B : Fin 257 → RatBounds) (P : Parameters) :
    v236 B P = (((1-(P.B:ℝ))/2)/hi B 203)^((P.E:ℝ)-1) := by
  norm_num [v236, v235, v234, v233, v232, v231, v230, v229, v228, v227, v204, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_247 (B : Fin 257 → RatBounds) (P : Parameters) :
    v247 B P = (((1-(P.B:ℝ))/2)/lo B 188)^((P.e:ℝ)-1) := by
  norm_num [v247, v246, v245, v244, v243, v242, v241, v240, v239, v238, v189, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_256 (B : Fin 257 → RatBounds) (P : Parameters) :
    v256 B P = rightSlope B P := by
  norm_num [v256, v255, v254, v253, v252, v251, v250, v249, v237, v215, v115, v15, v14, v13, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
