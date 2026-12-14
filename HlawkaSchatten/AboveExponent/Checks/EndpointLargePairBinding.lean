module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointMathematicsV3
public import HlawkaSchatten.AboveExponent.Comparison.LargePairKernelFunction
public import Mathlib.Tactic.FieldSimp
/-! Exact binding of the checked endpoint expression to the actual large-pair K1 consumer. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.AboveExponent
open SourceTemplate

theorem endpointDistance_eq_largePairD (p tau T : ℝ) :
    endpointDistance p tau T = largePairD p (normalizedModel p tau 0).r ((2:ℝ)^(1/p)) T := by
  unfold endpointDistance largePairD largePairV largePairB
  ring

theorem endpointR_eq_largePairR (p tau T : ℝ) (hT : 0 < T) :
    endpointR p tau T = largePairR p (normalizedModel p tau 0).r
      (normalizedModel p tau 0).C ((2:ℝ)^(1/p)) T := by
  have hpow : T^p = T^(p-1)*T := by
    rw [← Real.rpow_add_one hT.ne']
    congr 1
    ring
  unfold endpointR largePairR largePairB
  rw [hpow]
  field_simp [hT.ne', (Real.rpow_pos_of_pos hT (p-1)).ne']
  <;> ring

theorem endpointValue_eq_largePairK1 (p tau T : ℝ) (htau : tau ≤ 1) (hT : 0 < T) :
    endpointValue p tau T = largePairK1 p (normalizedModel p tau 0).r
      (normalizedModel p tau 0).C ((2:ℝ)^(1/p)) T := by
  let r := (normalizedModel p tau 0).r
  let C := (normalizedModel p tau 0).C
  have hr : 0 ≤ r := by dsimp [r, normalizedModel]; linarith only [htau]
  have hC : 0 < C := by
    change 0 < (1+2*r^p)^(-1/p)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hpow : T^p = T^(p-1)*T := by
    rw [← Real.rpow_add_one hT.ne']
    congr 1
    ring
  have hu : (r*C/T)^(p-1) = C^(p-1)*r^(p-1)*T/T^p := by
    rw [Real.div_rpow (mul_nonneg hr hC.le) hT.le, Real.mul_rpow hr hC.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT (p-1)).ne', hT.ne']
    <;> ring
  have hh : C^(p-1)*(1-largePairB p T)/T^p+(1-C^(p-1))/T^p-(r*C/T)^(p-1) =
      largePairH p r C T := by
    rw [hu]
    unfold largePairH
    ring
  unfold endpointValue
  change T^(p-2)/endpointR p tau T *
      (C^(p-1)*(1-largePairB p T)/T^p+(1-C^(p-1))/T^p-(r*C/T)^(p-1))^2 /
      (endpointDistance p tau T)^2 = _
  rw [hh, endpointR_eq_largePairR p tau T hT, endpointDistance_eq_largePairD]
  dsimp only [largePairK1]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
