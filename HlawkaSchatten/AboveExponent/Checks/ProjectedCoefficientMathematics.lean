module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
public import Mathlib.Tactic.Ring
/-! Explicit mathematical identities for the authentic projected coefficients and selected constants. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem base_11 (p tau mu : ℝ) : EndpointNormalizedModel541.v11 p tau mu =
    (normalizedModel p tau mu).a := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.a (EndpointNormalizedModel541.normalized_model p tau mu)
theorem base_22 (p tau mu : ℝ) : EndpointNormalizedModel541.v22 p tau mu =
    (normalizedModel p tau mu).u := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.u (EndpointNormalizedModel541.normalized_model p tau mu)
theorem base_47 (p tau mu : ℝ) : EndpointNormalizedModel541.v47 p tau mu =
    (normalizedModel p tau mu).d := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.d (EndpointNormalizedModel541.normalized_model p tau mu)
theorem base_56 (p tau mu : ℝ) : EndpointNormalizedModel541.v56 p tau mu =
    (normalizedModel p tau mu).nStar := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.nStar (EndpointNormalizedModel541.normalized_model p tau mu)
theorem base_102 (p tau mu : ℝ) : EndpointNormalizedModel541.v102 p tau mu =
    (normalizedModel p tau mu).A := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.A (EndpointNormalizedModel541.normalized_model p tau mu)
def lo (B : Fin 503 → RatBounds) (i : Fin 503) : ℝ := (B i).lo
def hi (B : Fin 503 → RatBounds) (i : Fin 503) : ℝ := (B i).hi
noncomputable def selected0 (B : Fin 503 → RatBounds) : ℝ :=
  max (lo B 157 - hi B 183 * (1 / lo B 47 - 1)) ((lo B 157 + lo B 219) / 2)
noncomputable def selected1 (B : Fin 503 → RatBounds) : ℝ :=
  max (lo B 278 - hi B 326) ((lo B 278 + lo B 354) / 2)
noncomputable def selected2 (B : Fin 503 → RatBounds) : ℝ :=
  max (lo B 403 - hi B 451) ((lo B 403 + lo B 479) / 2)
theorem model_128 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v128 B thetaQ p tau mu = ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50)) := by
  norm_num [v128, v127, v126, v125, v124, v123, v122, v104, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_133 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v133 B thetaQ p tau mu = (normalizedModel p tau mu).A / (19/50) := by
  norm_num [v133, v132, v131, v130, v129, v104, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_134 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v134 B thetaQ p tau mu = (normalizedModel p tau mu).d ^ p := by
  norm_num [v134, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_157 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v157 B thetaQ p tau mu = (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50)))/2 := by
  norm_num [v157, v156, v155, v154, v153, v152, v151, v150, v149, v148, v147, v146, v145, v144, v143, v128, v127, v126, v125, v124, v123, v122, v104, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_183 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v183 B thetaQ p tau mu = (p-1)*(p-2)*(2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50))-1)/6 := by
  norm_num [v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, v162, v161, v128, v127, v126, v125, v124, v123, v122, v104, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_193 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v193 B thetaQ p tau mu = (p-1)/2 := by
  norm_num [v193, v192, v191, v190, v189, v188, v187, v186, v185, v184, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_217 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v217 B thetaQ p tau mu = (lo B 157)^2 - (hi B 183)^2 / (lo B 134 * (lo B 193)^2) := by
  norm_num [v217, v216, v215, v214, v213, v212, v211, v210, v209, v208, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_225 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v225 B thetaQ p tau mu = selected0 B := by
  norm_num [v225, v224, v223, v222, v221, v220, v202, v201, v200, v199, v198, v197, v196, v195, v194, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_235 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v235 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).d^(p-2) := by
  norm_num [v235, v234, v233, v232, v231, v230, v229, v228, v225, v224, v223, v222, v221, v220, v202, v201, v200, v199, v198, v197, v196, v195, v194, v133, v132, v131, v130, v129, v104, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_242 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v242 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).u^(p-2) := by
  norm_num [v242, v241, v240, v239, v238, v237, v236, v228, v225, v224, v223, v222, v221, v220, v202, v201, v200, v199, v198, v197, v196, v195, v194, v133, v132, v131, v130, v129, v104, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_249 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v249 B thetaQ p tau mu = ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar) := by
  norm_num [v249, v248, v247, v246, v245, v244, v243, v121, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_254 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v254 B thetaQ p tau mu = (normalizedModel p tau mu).A := by
  norm_num [v254, v253, v252, v251, v250, v121, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_255 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v255 B thetaQ p tau mu = (normalizedModel p tau mu).d^p := by
  norm_num [v255, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_278 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v278 B thetaQ p tau mu = (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/2 := by
  norm_num [v278, v277, v276, v275, v274, v273, v272, v271, v270, v269, v268, v267, v266, v265, v264, v249, v248, v247, v246, v245, v244, v243, v121, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_326 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v326 B thetaQ p tau mu = (p-1)*(p-2)*((1-2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/6+(3-p)*max (1-3*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar)) 0/24) := by
  norm_num [v326, v325, v324, v323, v322, v321, v320, v319, v318, v317, v316, v315, v314, v313, v312, v311, v310, v309, v308, v307, v306, v305, v304, v303, v302, v301, v300, v299, v298, v297, v296, v295, v294, v293, v292, v291, v290, v289, v288, v287, v286, v285, v284, v283, v282, v249, v248, v247, v246, v245, v244, v243, v121, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_334 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v334 B thetaQ p tau mu = (p-1)/p := by
  norm_num [v334, v333, v332, v331, v330, v329, v328, v327, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_352 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v352 B thetaQ p tau mu = (lo B 278)^2 - (hi B 326)^2 / (lo B 255 * (lo B 334)^2) := by
  norm_num [v352, v351, v350, v349, v348, v347, v346, v345, v344, v343, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_360 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v360 B thetaQ p tau mu = selected1 B := by
  norm_num [v360, v359, v358, v357, v356, v355, v337, v336, v335, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_370 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v370 B thetaQ p tau mu = (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).d^(p-2) := by
  norm_num [v370, v369, v368, v367, v366, v365, v364, v363, v360, v359, v358, v357, v356, v355, v337, v336, v335, v254, v253, v252, v251, v250, v121, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_377 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v377 B thetaQ p tau mu = (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).u^(p-2) := by
  norm_num [v377, v376, v375, v374, v373, v372, v371, v363, v360, v359, v358, v357, v356, v355, v337, v336, v335, v254, v253, v252, v251, v250, v121, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_403 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v403 B thetaQ p tau mu = (p-1)*(1-(thetaQ : ℝ))/2 := by
  norm_num [v403, v402, v401, v400, v399, v398, v397, v396, v395, v394, v393, v392, v391, v390, v389, v378, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_451 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v451 B thetaQ p tau mu = (p-1)*(p-2)*((1-2*(thetaQ : ℝ))/6+(3-p)*max (1-3*(thetaQ : ℝ)) 0/24) := by
  norm_num [v451, v450, v449, v448, v447, v446, v445, v444, v443, v442, v441, v440, v439, v438, v437, v436, v435, v434, v433, v432, v431, v430, v429, v428, v427, v426, v425, v424, v423, v422, v421, v420, v419, v418, v417, v416, v415, v414, v413, v412, v411, v410, v409, v408, v407, v378, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_459 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v459 B thetaQ p tau mu = (p-1)/p := by
  norm_num [v459, v458, v457, v456, v455, v454, v453, v452, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_477 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v477 B thetaQ p tau mu = (lo B 403)^2 - (hi B 451)^2 / (lo B 380 * (lo B 459)^2) := by
  norm_num [v477, v476, v475, v474, v473, v472, v471, v470, v469, v468, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_485 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v485 B thetaQ p tau mu = selected2 B := by
  norm_num [v485, v484, v483, v482, v481, v480, v462, v461, v460, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_495 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v495 B thetaQ p tau mu = mu * selected2 B * (normalizedModel p tau mu).a^(p-2) := by
  norm_num [v495, v494, v493, v492, v491, v490, v489, v488, v485, v484, v483, v482, v481, v480, v462, v461, v460, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_498 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v498 B thetaQ p tau mu = min (lo B 235) (lo B 370) := by
  norm_num [v498, v497, v496, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_501 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v501 B thetaQ p tau mu = min (lo B 242) (lo B 377) := by
  norm_num [v501, v500, v499, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
theorem model_502 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v502 B thetaQ p tau mu = lo B 495 := by
  norm_num [v502, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
