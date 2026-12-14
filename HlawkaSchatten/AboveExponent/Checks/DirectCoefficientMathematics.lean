module
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplateV2
public import Mathlib.Tactic.Ring
/-! The actual 4b coefficients, with exponent and Y fences linked to the same original closed graph. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def lo (B : Fin 754 → RatBounds) (i : Fin 754) : ℝ := (B i).lo
def hi (B : Fin 754 → RatBounds) (i : Fin 754) : ℝ := (B i).hi
noncomputable def Hfixed (ep X Y : ℝ) : ℝ :=
  (X^ep-Y^ep-ep*Y^(ep-1)*(X-Y))/(ep*(X-Y)^2)
noncomputable def directValue (p v Y e E : ℝ) : ℝ :=
  min ((p-1-v)*Y^(p-2)/p)
    ((p-1)*(Hfixed E 1 Y/(E-1)-v*Hfixed e Y 1/(e-1)))
theorem model_128 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v128 B thetaQ p tau mu = ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
  norm_num [v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_133 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v133 B thetaQ p tau mu = (normalizedModel p tau mu).A/(19/50) := by
  norm_num [v133, v132, v131, v130, v129, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_149 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v149 B thetaQ p tau mu = 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(p-2) := by
  norm_num [v149, v148, v147, v146, v145, v144, v143, v142, v141, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_252 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v252 B thetaQ p tau mu = directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 47) (lo B 0) (hi B 0) := by
  norm_num [v252, v251, v250, v249, v248, v247, v246, v245, v244, v243, v242, v241, v240, v239, v238, v237, v236, v235, v234, v233, v232, v231, v230, v229, v228, v227, v226, v225, v224, v223, v222, v221, v220, v219, v218, v217, v216, v215, v214, v213, v212, v211, v210, v209, v208, v207, v206, v205, v204, v203, v202, v201, v200, v199, v198, v197, v196, v195, v194, v193, v192, v191, v190, v189, v188, v187, v186, v185, v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, v162, v161, v160, v159, v158, v157, v156, v155, v154, v153, v152, v151, v150, v136, v135, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_253 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v253 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 47) (lo B 0) (hi B 0)) := by
  norm_num [v253, v252, v251, v250, v249, v248, v247, v246, v245, v244, v243, v242, v241, v240, v239, v238, v237, v236, v235, v234, v233, v232, v231, v230, v229, v228, v227, v226, v225, v224, v223, v222, v221, v220, v219, v218, v217, v216, v215, v214, v213, v212, v211, v210, v209, v208, v207, v206, v205, v204, v203, v202, v201, v200, v199, v198, v197, v196, v195, v194, v193, v192, v191, v190, v189, v188, v187, v186, v185, v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, v162, v161, v160, v159, v158, v157, v156, v155, v154, v153, v152, v151, v150, v136, v135, v133, v132, v131, v130, v129, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_269 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v269 B thetaQ p tau mu = 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(p-2) := by
  norm_num [v269, v268, v267, v266, v265, v264, v263, v262, v261, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_372 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v372 B thetaQ p tau mu = directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 22) (lo B 0) (hi B 0) := by
  norm_num [v372, v371, v370, v369, v368, v367, v366, v365, v364, v363, v362, v361, v360, v359, v358, v357, v356, v355, v354, v353, v352, v351, v350, v349, v348, v347, v346, v345, v344, v343, v342, v341, v340, v339, v338, v337, v336, v335, v334, v333, v332, v331, v330, v329, v328, v327, v326, v325, v324, v323, v322, v321, v320, v319, v318, v317, v316, v315, v314, v313, v312, v311, v310, v309, v308, v307, v306, v305, v304, v303, v302, v301, v300, v299, v298, v297, v296, v295, v294, v293, v292, v291, v290, v289, v288, v287, v286, v285, v284, v283, v282, v281, v280, v279, v278, v277, v276, v275, v274, v273, v272, v271, v270, v256, v255, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_373 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v373 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 22) (lo B 0) (hi B 0)) := by
  norm_num [v373, v372, v371, v370, v369, v368, v367, v366, v365, v364, v363, v362, v361, v360, v359, v358, v357, v356, v355, v354, v353, v352, v351, v350, v349, v348, v347, v346, v345, v344, v343, v342, v341, v340, v339, v338, v337, v336, v335, v334, v333, v332, v331, v330, v329, v328, v327, v326, v325, v324, v323, v322, v321, v320, v319, v318, v317, v316, v315, v314, v313, v312, v311, v310, v309, v308, v307, v306, v305, v304, v303, v302, v301, v300, v299, v298, v297, v296, v295, v294, v293, v292, v291, v290, v289, v288, v287, v286, v285, v284, v283, v282, v281, v280, v279, v278, v277, v276, v275, v274, v273, v272, v271, v270, v256, v255, v133, v132, v131, v130, v129, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_380 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v380 B thetaQ p tau mu = ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) := by
  norm_num [v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_385 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v385 B thetaQ p tau mu = (normalizedModel p tau mu).A := by
  norm_num [v385, v384, v383, v382, v381, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_401 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v401 B thetaQ p tau mu = 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar)*(p-2) := by
  norm_num [v401, v400, v399, v398, v397, v396, v395, v394, v393, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_504 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v504 B thetaQ p tau mu = directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 47) (lo B 0) (hi B 0) := by
  norm_num [v504, v503, v502, v501, v500, v499, v498, v497, v496, v495, v494, v493, v492, v491, v490, v489, v488, v487, v486, v485, v484, v483, v482, v481, v480, v479, v478, v477, v476, v475, v474, v473, v472, v471, v470, v469, v468, v467, v466, v465, v464, v463, v462, v461, v460, v459, v458, v457, v456, v455, v454, v453, v452, v451, v450, v449, v448, v447, v446, v445, v444, v443, v442, v441, v440, v439, v438, v437, v436, v435, v434, v433, v432, v431, v430, v429, v428, v427, v426, v425, v424, v423, v422, v421, v420, v419, v418, v417, v416, v415, v414, v413, v412, v411, v410, v409, v408, v407, v406, v405, v404, v403, v402, v388, v387, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_505 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v505 B thetaQ p tau mu = (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 47) (lo B 0) (hi B 0)) := by
  norm_num [v505, v504, v503, v502, v501, v500, v499, v498, v497, v496, v495, v494, v493, v492, v491, v490, v489, v488, v487, v486, v485, v484, v483, v482, v481, v480, v479, v478, v477, v476, v475, v474, v473, v472, v471, v470, v469, v468, v467, v466, v465, v464, v463, v462, v461, v460, v459, v458, v457, v456, v455, v454, v453, v452, v451, v450, v449, v448, v447, v446, v445, v444, v443, v442, v441, v440, v439, v438, v437, v436, v435, v434, v433, v432, v431, v430, v429, v428, v427, v426, v425, v424, v423, v422, v421, v420, v419, v418, v417, v416, v415, v414, v413, v412, v411, v410, v409, v408, v407, v406, v405, v404, v403, v402, v388, v387, v385, v384, v383, v382, v381, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_521 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v521 B thetaQ p tau mu = 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar)*(p-2) := by
  norm_num [v521, v520, v519, v518, v517, v516, v515, v514, v513, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_624 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v624 B thetaQ p tau mu = directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 22) (lo B 0) (hi B 0) := by
  norm_num [v624, v623, v622, v621, v620, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v606, v605, v604, v603, v602, v601, v600, v599, v598, v597, v596, v595, v594, v593, v592, v591, v590, v589, v588, v587, v586, v585, v584, v583, v582, v581, v580, v579, v578, v577, v576, v575, v574, v573, v572, v571, v570, v569, v568, v567, v566, v565, v564, v563, v562, v561, v560, v559, v558, v557, v556, v555, v554, v553, v552, v551, v550, v549, v548, v547, v546, v545, v544, v543, v542, v541, v540, v539, v538, v537, v536, v535, v534, v533, v532, v531, v530, v529, v528, v527, v526, v525, v524, v523, v522, v508, v507, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_625 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v625 B thetaQ p tau mu = (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 22) (lo B 0) (hi B 0)) := by
  norm_num [v625, v624, v623, v622, v621, v620, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v606, v605, v604, v603, v602, v601, v600, v599, v598, v597, v596, v595, v594, v593, v592, v591, v590, v589, v588, v587, v586, v585, v584, v583, v582, v581, v580, v579, v578, v577, v576, v575, v574, v573, v572, v571, v570, v569, v568, v567, v566, v565, v564, v563, v562, v561, v560, v559, v558, v557, v556, v555, v554, v553, v552, v551, v550, v549, v548, v547, v546, v545, v544, v543, v542, v541, v540, v539, v538, v537, v536, v535, v534, v533, v532, v531, v530, v529, v528, v527, v526, v525, v524, v523, v522, v508, v507, v385, v384, v383, v382, v381, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_626 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v626 B thetaQ p tau mu = (thetaQ:ℝ) := by
  norm_num [v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_642 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v642 B thetaQ p tau mu = 2-(thetaQ:ℝ)*(p-2) := by
  norm_num [v642, v641, v640, v639, v638, v637, v636, v635, v634, v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_745 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v745 B thetaQ p tau mu = directValue p (thetaQ:ℝ) (lo B 11) (lo B 0) (hi B 0) := by
  norm_num [v745, v744, v743, v742, v741, v740, v739, v738, v737, v736, v735, v734, v733, v732, v731, v730, v729, v728, v727, v726, v725, v724, v723, v722, v721, v720, v719, v718, v717, v716, v715, v714, v713, v712, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v698, v697, v696, v695, v694, v693, v692, v691, v690, v689, v688, v687, v686, v685, v684, v683, v682, v681, v680, v679, v678, v677, v676, v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v648, v647, v646, v645, v644, v643, v629, v628, v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_746 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v746 B thetaQ p tau mu = mu*(directValue p (thetaQ:ℝ) (lo B 11) (lo B 0) (hi B 0)) := by
  norm_num [v746, v745, v744, v743, v742, v741, v740, v739, v738, v737, v736, v735, v734, v733, v732, v731, v730, v729, v728, v727, v726, v725, v724, v723, v722, v721, v720, v719, v718, v717, v716, v715, v714, v713, v712, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v698, v697, v696, v695, v694, v693, v692, v691, v690, v689, v688, v687, v686, v685, v684, v683, v682, v681, v680, v679, v678, v677, v676, v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v648, v647, v646, v645, v644, v643, v629, v628, v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_749 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v749 B thetaQ p tau mu = min (lo B 253) (lo B 505) := by
  norm_num [v749, v748, v747, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_752 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v752 B thetaQ p tau mu = min (lo B 373) (lo B 625) := by
  norm_num [v752, v751, v750, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_753 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v753 B thetaQ p tau mu = lo B 746 := by
  norm_num [v753, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
