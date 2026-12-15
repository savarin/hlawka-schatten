module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointMathematicsV3
/-! Exact direct small-pair, both actual endpoints and original fixed-D formulas. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def smallValue (p tau : ℝ) : ℝ :=
  let cy := normalizedModel p tau 0
  let b0 := (1 - (3/10 : ℝ)^p) ^ (1/p)
  let q0 := (3/10 : ℝ) / b0
  max ((7/4 : ℝ)*(p-1)^2*cy.r^(p-2)/p)
    ((p-1)/6*(2*cy.r^(p-2)+q0^(p-2))) / (cy.C*b0^(2*p-1)) * (17/14)
def lo (B : Fin 1083 → RatBounds) (i : Fin 1083) : ℝ := (B i).lo
def hi (B : Fin 1083 → RatBounds) (i : Fin 1083) : ℝ := (B i).hi
noncomputable def cd (B : Fin 1083 → RatBounds) : ℝ := min (lo B 253) (lo B 505)
noncomputable def co (B : Fin 1083 → RatBounds) : ℝ := min (lo B 373) (lo B 625)
noncomputable def cw (B : Fin 1083 → RatBounds) : ℝ := lo B 746
noncomputable def fixedM (B : Fin 1083 → RatBounds) (Dq : ℚ) : ℝ := 2*co B-(hi B 74)^2/(Dq:ℝ)
noncomputable def fixedZ (B : Fin 1083 → RatBounds) (Dq : ℚ) : ℝ := min (1/(2*(Dq:ℝ))) (1/((3/2:ℝ)/cw B+2/fixedM B Dq))
noncomputable def fixedGoal (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) : ℝ := 4*(thetaQ:ℝ)*lo B 68*fixedZ B Dq
theorem model_749 (B : Fin 1083 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    DirectCoefficientTemplate.v749 (prefixBounds B) thetaQ p tau mu = cd B := by
  simpa [cd, lo, DirectCoefficientTemplate.lo, prefixBounds] using
    DirectCoefficientTemplate.model_749 (prefixBounds B) thetaQ p tau mu
theorem model_752 (B : Fin 1083 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    DirectCoefficientTemplate.v752 (prefixBounds B) thetaQ p tau mu = co B := by
  simpa [co, lo, DirectCoefficientTemplate.lo, prefixBounds] using
    DirectCoefficientTemplate.model_752 (prefixBounds B) thetaQ p tau mu
theorem model_753 (B : Fin 1083 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    DirectCoefficientTemplate.v753 (prefixBounds B) thetaQ p tau mu = cw B := by
  simpa [cw, lo, DirectCoefficientTemplate.lo, prefixBounds] using
    DirectCoefficientTemplate.model_753 (prefixBounds B) thetaQ p tau mu
theorem model_841 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v841 B thetaQ Dq p tau mu = smallValue p tau := by
  norm_num [v841, v840, v839, v838, v837, v836, v835, v834, v833, v832, v831, v830, v829, v828, v827, v826, v825, v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v801, v800, v799, v798, v797, v796, v795, v794, v793, v792, v791, v790, v786, v785, v784, v783, v782, v781, v780, v779, v778, v777, v776, v775, v774, v773, v772, v771, v770, v769, v768, v767, v766, v765, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_928 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v928 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointR p tau (3/10) := by
  norm_num [v928, v927, v926, v925, v924, v923, v922, v921, v920, v919, v918, v917, v916, v915, v914, v913, v912, v911, v910, v909, v908, v907, v906, v905, v904, v903, v902, v872, v871, v870, v869, v868, v867, v866, v865, v864, v863, v862, v861, v860, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_933 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v933 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointDistance p tau (3/10) := by
  norm_num [v933, v932, v931, v930, v929, v901, v900, v899, v898, v897, v872, v871, v870, v869, v868, v867, v866, v865, v864, v863, v862, v861, v860, v764, v763, v762, v761, v760, v759, v758, v757, v756, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_951 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v951 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointValue p tau (3/10) := by
  norm_num [v951, v950, v949, v948, v947, v946, v945, v944, v943, v942, v941, v940, v939, v938, v937, v936, v935, v934, v933, v932, v931, v930, v929, v928, v927, v926, v925, v924, v923, v922, v921, v920, v919, v918, v917, v916, v915, v914, v913, v912, v911, v910, v909, v908, v907, v906, v905, v904, v903, v902, v901, v900, v899, v898, v897, v896, v895, v894, v893, v892, v891, v890, v889, v888, v887, v886, v885, v884, v883, v882, v881, v880, v879, v878, v877, v876, v875, v874, v873, v872, v871, v870, v869, v868, v867, v866, v865, v864, v863, v862, v861, v860, v842, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1020 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1020 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointR p tau (7/10) := by
  norm_num [v1020, v1019, v1018, v1017, v1016, v1015, v1014, v1013, v1012, v1011, v1010, v1009, v1008, v1007, v1006, v1005, v1004, v1003, v1002, v1001, v1000, v999, v998, v997, v996, v995, v994, v964, v963, v962, v961, v960, v959, v958, v957, v956, v955, v954, v953, v952, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1025 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1025 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointDistance p tau (7/10) := by
  norm_num [v1025, v1024, v1023, v1022, v1021, v993, v992, v991, v990, v989, v964, v963, v962, v961, v960, v959, v958, v957, v956, v955, v954, v953, v952, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1043 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1043 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointValue p tau (7/10) := by
  norm_num [v1043, v1042, v1041, v1040, v1039, v1038, v1037, v1036, v1035, v1034, v1033, v1032, v1031, v1030, v1029, v1028, v1027, v1026, v1025, v1024, v1023, v1022, v1021, v1020, v1019, v1018, v1017, v1016, v1015, v1014, v1013, v1012, v1011, v1010, v1009, v1008, v1007, v1006, v1005, v1004, v1003, v1002, v1001, v1000, v999, v998, v997, v996, v995, v994, v993, v992, v991, v990, v989, v988, v987, v986, v985, v984, v983, v982, v981, v980, v979, v978, v977, v976, v975, v974, v973, v972, v971, v970, v969, v968, v967, v966, v965, v964, v963, v962, v961, v960, v959, v958, v957, v956, v955, v954, v953, v952, v842, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1044 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1044 B thetaQ Dq p tau mu = max (ProjectedEndpointTemplate.endpointValue p tau (3/10)) (ProjectedEndpointTemplate.endpointValue p tau (7/10)) := by
  norm_num [v1044, v1043, v1042, v1041, v1040, v1039, v1038, v1037, v1036, v1035, v1034, v1033, v1032, v1031, v1030, v1029, v1028, v1027, v1026, v1025, v1024, v1023, v1022, v1021, v1020, v1019, v1018, v1017, v1016, v1015, v1014, v1013, v1012, v1011, v1010, v1009, v1008, v1007, v1006, v1005, v1004, v1003, v1002, v1001, v1000, v999, v998, v997, v996, v995, v994, v993, v992, v991, v990, v989, v988, v987, v986, v985, v984, v983, v982, v981, v980, v979, v978, v977, v976, v975, v974, v973, v972, v971, v970, v969, v968, v967, v966, v965, v964, v963, v962, v961, v960, v959, v958, v957, v956, v955, v954, v953, v952, v951, v950, v949, v948, v947, v946, v945, v944, v943, v942, v941, v940, v939, v938, v937, v936, v935, v934, v933, v932, v931, v930, v929, v928, v927, v926, v925, v924, v923, v922, v921, v920, v919, v918, v917, v916, v915, v914, v913, v912, v911, v910, v909, v908, v907, v906, v905, v904, v903, v902, v901, v900, v899, v898, v897, v896, v895, v894, v893, v892, v891, v890, v889, v888, v887, v886, v885, v884, v883, v882, v881, v880, v879, v878, v877, v876, v875, v874, v873, v872, v871, v870, v869, v868, v867, v866, v865, v864, v863, v862, v861, v860, v842, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1045 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1045 B thetaQ Dq p tau mu = (Dq : ℝ) := by
  norm_num [v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1053 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1053 B thetaQ Dq p tau mu = 1/cd B+(hi B 1)^2/(2*co B) := by
  norm_num [v1053, v1052, v1051, v1050, v1049, v1048, v1047, v1046, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1054 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1054 B thetaQ Dq p tau mu = (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B)) := by
  norm_num [v1054, v1053, v1052, v1051, v1050, v1049, v1048, v1047, v1046, v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1060 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1060 B thetaQ Dq p tau mu = fixedM B Dq := by
  norm_num [v1060, v1059, v1058, v1057, v1056, v1055, v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1072 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1072 B thetaQ Dq p tau mu = fixedZ B Dq := by
  norm_num [v1072, v1071, v1070, v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1077 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1077 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq := by
  norm_num [v1077, v1076, v1075, v1074, v1073, v1072, v1071, v1070, v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1079 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1079 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 841 := by
  norm_num [v1079, v1078, v1077, v1076, v1075, v1074, v1073, v1072, v1071, v1070, v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1081 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1081 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 1044 := by
  norm_num [v1081, v1080, v1077, v1076, v1075, v1074, v1073, v1072, v1071, v1070, v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1045, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
theorem model_1082 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1082 B thetaQ Dq p tau mu = hi B 32 := by
  norm_num [v1082, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
