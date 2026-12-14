module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
public import Mathlib.Tactic.Ring
/-! Actual small-pair value, both endpoint values and fixed-D payment formulas. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem base_32 (p tau mu : ℝ) : EndpointNormalizedModel541.v32 p tau mu =
    (normalizedModel p tau mu).r := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.r (EndpointNormalizedModel541.normalized_model p tau mu)
theorem base_46 (p tau mu : ℝ) : EndpointNormalizedModel541.v46 p tau mu =
    (normalizedModel p tau mu).C := by
  simpa only [EndpointNormalizedModel541.interpretedModel] using
    congrArg RealNormalizedRoots.C (EndpointNormalizedModel541.normalized_model p tau mu)
noncomputable def smallValue (p tau : ℝ) : ℝ :=
  let cy := normalizedModel p tau 0
  let b0 := (1 - (3/10 : ℝ)^p) ^ (1/p)
  let q0 := (3/10 : ℝ) / b0
  max ((7/4 : ℝ)*(p-1)^2*cy.r^(p-2)/p)
    ((p-1)/2*((2*cy.r+q0)/3)^(p-2)) / (cy.C*b0^(2*p-1))
noncomputable def endpointR (p tau T : ℝ) : ℝ :=
  let cy := normalizedModel p tau 0
  let b := (1-T^p)^(1/p)
  cy.C*(1-b^(p-1))/T^p+(1-cy.C)/T^p-(2:ℝ)^(1/p)*cy.r*cy.C/T
noncomputable def endpointDistance (p tau T : ℝ) : ℝ :=
  let cy := normalizedModel p tau 0
  1-(2:ℝ)^(1/p)*(cy.r*(1-T^p)^(1/p)/T)
noncomputable def endpointValue (p tau T : ℝ) : ℝ :=
  let cy := normalizedModel p tau 0
  let b := (1-T^p)^(1/p)
  let L := cy.C^(p-1)*(1-b)/T^p+(1-cy.C^(p-1))/T^p
  let U := (cy.r*cy.C/T)^(p-1)
  T^(p-2)/endpointR p tau T*(L-U)^2/(endpointDistance p tau T)^2
def lo (B : Fin 830 → RatBounds) (i : Fin 830) : ℝ := (B i).lo
def hi (B : Fin 830 → RatBounds) (i : Fin 830) : ℝ := (B i).hi
noncomputable def cd (B : Fin 830 → RatBounds) : ℝ := min (lo B 235) (lo B 370)
noncomputable def co (B : Fin 830 → RatBounds) : ℝ := min (lo B 242) (lo B 377)
noncomputable def cw (B : Fin 830 → RatBounds) : ℝ := lo B 495
noncomputable def fixedM (B : Fin 830 → RatBounds) (Dq : ℚ) : ℝ := 2*co B-(hi B 74)^2/(Dq:ℝ)
noncomputable def fixedZ (B : Fin 830 → RatBounds) (Dq : ℚ) : ℝ := min (1/(2*(Dq:ℝ))) (1/((3/2:ℝ)/cw B+2/fixedM B Dq))
noncomputable def fixedGoal (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) : ℝ := 4*(thetaQ:ℝ)*lo B 68*fixedZ B Dq
theorem model_588 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v588 B thetaQ Dq p tau mu = smallValue p tau := by
  norm_num [v588, v587, v586, v585, v584, v583, v582, v581, v580, v579, v578, v577, v576, v575, v574, v573, v572, v571, v570, v569, v568, v567, v566, v565, v564, v563, v562, v561, v560, v559, v558, v557, v556, v555, v554, v553, v552, v551, v550, v549, v548, v547, v546, v545, v544, v543, v542, v541, v540, v539, v535, v534, v533, v532, v531, v530, v529, v528, v527, v526, v525, v524, v523, v522, v521, v520, v519, v518, v517, v516, v515, v514, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_675 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v675 B thetaQ Dq p tau mu = endpointR p tau (3/10) := by
  norm_num [v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_680 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v680 B thetaQ Dq p tau mu = endpointDistance p tau (3/10) := by
  norm_num [v680, v679, v678, v677, v676, v648, v647, v646, v645, v644, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v513, v512, v511, v510, v509, v508, v507, v506, v505, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_698 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v698 B thetaQ Dq p tau mu = endpointValue p tau (3/10) := by
  norm_num [v698, v697, v696, v695, v694, v693, v692, v691, v690, v689, v688, v687, v686, v685, v684, v683, v682, v681, v680, v679, v678, v677, v676, v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v648, v647, v646, v645, v644, v643, v642, v641, v640, v639, v638, v637, v636, v635, v634, v633, v632, v631, v630, v629, v628, v627, v626, v625, v624, v623, v622, v621, v620, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v589, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_767 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v767 B thetaQ Dq p tau mu = endpointR p tau (17/25) := by
  norm_num [v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, v754, v753, v752, v751, v750, v749, v748, v747, v746, v745, v744, v743, v742, v741, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_772 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v772 B thetaQ Dq p tau mu = endpointDistance p tau (17/25) := by
  norm_num [v772, v771, v770, v769, v768, v740, v739, v738, v737, v736, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_790 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v790 B thetaQ Dq p tau mu = endpointValue p tau (17/25) := by
  norm_num [v790, v789, v788, v787, v786, v785, v784, v783, v782, v781, v780, v779, v778, v777, v776, v775, v774, v773, v772, v771, v770, v769, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, v754, v753, v752, v751, v750, v749, v748, v747, v746, v745, v744, v743, v742, v741, v740, v739, v738, v737, v736, v735, v734, v733, v732, v731, v730, v729, v728, v727, v726, v725, v724, v723, v722, v721, v720, v719, v718, v717, v716, v715, v714, v713, v712, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v589, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_791 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v791 B thetaQ Dq p tau mu = max (endpointValue p tau (3/10)) (endpointValue p tau (17/25)) := by
  norm_num [v791, v790, v789, v788, v787, v786, v785, v784, v783, v782, v781, v780, v779, v778, v777, v776, v775, v774, v773, v772, v771, v770, v769, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, v754, v753, v752, v751, v750, v749, v748, v747, v746, v745, v744, v743, v742, v741, v740, v739, v738, v737, v736, v735, v734, v733, v732, v731, v730, v729, v728, v727, v726, v725, v724, v723, v722, v721, v720, v719, v718, v717, v716, v715, v714, v713, v712, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v698, v697, v696, v695, v694, v693, v692, v691, v690, v689, v688, v687, v686, v685, v684, v683, v682, v681, v680, v679, v678, v677, v676, v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v648, v647, v646, v645, v644, v643, v642, v641, v640, v639, v638, v637, v636, v635, v634, v633, v632, v631, v630, v629, v628, v627, v626, v625, v624, v623, v622, v621, v620, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v589, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_792 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v792 B thetaQ Dq p tau mu = (Dq : ℝ) := by
  norm_num [v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_800 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v800 B thetaQ Dq p tau mu = 1/cd B+(hi B 1)^2/(2*co B) := by
  norm_num [v800, v799, v798, v797, v796, v795, v794, v793, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_801 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v801 B thetaQ Dq p tau mu = (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B)) := by
  norm_num [v801, v800, v799, v798, v797, v796, v795, v794, v793, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_807 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v807 B thetaQ Dq p tau mu = fixedM B Dq := by
  norm_num [v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_819 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v819 B thetaQ Dq p tau mu = fixedZ B Dq := by
  norm_num [v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_824 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v824 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq := by
  norm_num [v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_826 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v826 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 588 := by
  norm_num [v826, v825, v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_828 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v828 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 791 := by
  norm_num [v828, v827, v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_829 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v829 B thetaQ Dq p tau mu = hi B 32 := by rfl
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
