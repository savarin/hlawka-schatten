/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairResponses
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairDistance
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairKernelPayment
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairEndpointExpressions
public import HlawkaSchatten.AboveExponent.Comparison.LargePairBasicBounds

/-! Endpoint payments use the actual scalar reference, all three joint bounds and the original budget. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

/-- All scalar enclosures and two finite signs remain explicit here for literal-row discharge. -/
theorem scalar_pair_endpoint_kernel {p r b C0 Rl Rh T L U B kh v z : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 33 / 250)
    (hC0 : (499 / 500 : ℝ) ≤ C0) (hCpower : C0 ≤ scalarCPower p r)
    (hRl : Rl ≤ scalarTrialR p r) (hRh : scalarTrialR p r ≤ Rh)
    (hT : T ∈ Icc (3 / 10 : ℝ) (7 / 10)) (hpoint : PairPointEnclosures p T L U B)
    (hL0 : 0 ≤ L) (hk : (2 : ℝ) ^ (1 / p) ≤ kh) (hcap : kh * b < 3 / 10)
    (hForward : 0 < largePairH p r (scalarReferenceC p r) T)
    (hA2 : 0 < pairEndpointA2 kh b L U B T) (hv : 0 ≤ v) (hz : 0 < z)
    (hPaid : z * pairEndpointA1 p C0 b Rl B T ^ 2 * B * T <
      4 * v * pairEndpointA2 kh b L U B T * pairEndpointE p kh b L T ^ 2) :
    largePairK1 p r (scalarReferenceC p r) ((2 : ℝ) ^ (1 / p)) T ≤ 4 * v / z := by
  have hp : 2 < p := by linarith only [hpL]
  have hp0 : 0 < p := by linarith only [hpL]
  have hr15 : r ≤ 3 / 20 := by linarith only [hrb, hb]
  have hb0 : 0 ≤ b := hr.le.trans hrb
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 10) hT.1
  have hT1 : T < 1 := hT.2.trans_lt (by norm_num)
  have hgamma := uniform_gamma_bounds hpL hpU
  have hg0 : 0 ≤ scalarTrialGamma p := (by norm_num : (0 : ℝ) ≤ 17 / 27).trans hgamma.1
  have hg1 : scalarTrialGamma p ≤ 1 := hgamma.2.trans (by norm_num)
  have hmargin : 0 ≤ C0 * T - 2 * scalarTrialGamma p * b := by
    have hC00 : 0 ≤ C0 := (by norm_num : (0 : ℝ) ≤ 499 / 500).trans hC0
    have hCT := mul_le_mul hC0 hT.1 (by norm_num : (0 : ℝ) ≤ 3 / 10) hC00
    have hgb := mul_le_mul hg1 hb hb0 (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hCT, hgb]
  have hB0 := (largePairB_pos hp0 hT0 hT1).le
  have hB1 : largePairB p T ≤ 1 :=
    (largePairB_tangent (by linarith only [hp] : 1 ≤ p) hT0 hT1).trans
      (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hLoss := (scalarCPower_bracket_bound hpL hpU hr.le hrb hRh).2.1
  let H : ℝ := 1 - scalarCPower p r * (largePairB p T + scalarTrialR p r * T)
  let P : ℝ := 1 - scalarReferenceC p r * largePairB p T ^ (p - 1) -
    (2 : ℝ) ^ (1 / p) * r * scalarReferenceC p r * T ^ (p - 1)
  have hCeq := (scalarReference_power_bindings hp0 hr.le hr15).2.2
  have hHraw : largePairH p r (scalarReferenceC p r) T = H / T ^ p := by
    dsimp only [largePairH, H]
    rw [hCeq]
    rfl
  have hH0 : 0 ≤ H := by
    rw [hHraw] at hForward
    exact ((div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hT0 p)).mp hForward).le
  have hHbound := pair_forward_response_upper (show 1 < p by linarith only [hp]) hr.le hrb hT0.le
    hpoint.base_lower hB0 hB1 hg0 hCpower hLoss hRl hmargin
  have hA1eq : 1 - B - (C0 * T - 2 * scalarTrialGamma p * b) * Rl =
      pairEndpointA1 p C0 b Rl B T / p := by
    dsimp only [pairEndpointA1, scalarTrialGamma]
    field_simp [hp0.ne']
    <;> ring
  rw [hA1eq] at hHbound
  have hPlower : pairEndpointA2 kh b L U B T / (T * B) ≤ P := by
    apply (div_le_iff₀ (mul_pos hT0 hpoint.base_positive)).mpr
    exact pair_reverse_response_lower (show 2 ≤ p by linarith only [hp]) hr.le hr15
      hT0 hT1 hpoint hk hrb
  have hP0 : 0 < P := (div_pos hA2 (mul_pos hT0 hpoint.base_positive)).trans_le hPlower
  have hdist := pair_distance_endpoint_bound hp0 hr.le hrb hT0 hT1 hpoint hL0 hk
    (hcap.trans_le hT.1)
  have hd0 : 0 < largePairD p r ((2 : ℝ) ^ (1 / p)) T := by
    have h := (div_pos hdist.1 hp0).trans_le hdist.2
    exact (mul_pos_iff_of_pos_left hT0).mp h
  have hbound := pair_kernel_budget hp0 hT0 hpoint.base_positive hA2 hdist.1 hH0 hHbound hPlower
    hdist.2 hv hz hPaid
  rw [largePairK1_raw_response hT0 hP0 hd0, hCeq]
  exact hbound

end HlawkaSchatten.AboveExponent.Uniform
