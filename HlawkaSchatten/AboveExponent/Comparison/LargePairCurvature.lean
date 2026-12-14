/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairKernelFunction

/-! # Positive second derivative at an actual endpoint-function critical point

Differentiating the actual local identity T K1′=K1 F transfers the
checked positive F derivative to K1's second derivative.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology

/-- Every actual interior critical point has positive second derivative under the original guards. -/
theorem largePairK1_second_pos_at_critical {p r C κ Q T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hH : 0 < largePairH p r C T) (hR : 0 < largePairR p r C κ T)
    (hd : 0 < largePairD p r κ T)
    (hLU : largePairL p r κ T ≤ 11 * (p - 2) / 20)
    (hzero : deriv (largePairK1 p r C κ) T = 0) :
    0 < deriv (deriv (largePairK1 p r C κ)) T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hKpos := largePairK1_pos hT hH hR hd
  have hFzero : largePairF p r C κ T = 0 := by
    have hh := largePairK1_weighted_derivative hp0 hT hT1 hH.ne' hR.ne' hd
    rw [hzero, mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hKpos.ne'
  have hFpositive := largePairF_deriv_pos_of_zero hp hpU hr hCeq hκeq hQ hT hT1 hQT
    hguard hH hR hd hLU hFzero
  have hFp : 0 < deriv (largePairF p r C κ) T := pos_of_mul_pos_right hFpositive hT.le
  have hHcont := (contDiffAt_largePairH 1 (r := r) (C := C) hp0 hT hT1).continuousAt
  have hRcont := (contDiffAt_largePairR 1 (r := r) (C := C) (κ := κ) hp0 hT hT1).continuousAt
  have hDcont := (contDiffAt_largePairD 1 (r := r) (κ := κ) hp0 hT hT1).continuousAt
  have hHne : ∀ᶠ t in 𝓝 T, largePairH p r C t ≠ 0 :=
    hHcont.eventually (eventually_ne_nhds hH.ne')
  have hRne : ∀ᶠ t in 𝓝 T, largePairR p r C κ t ≠ 0 :=
    hRcont.eventually (eventually_ne_nhds hR.ne')
  have hDpos : ∀ᶠ t in 𝓝 T, 0 < largePairD p r κ t :=
    hDcont.eventually (Ioi_mem_nhds hd)
  have he : (fun t : ℝ => t * deriv (largePairK1 p r C κ) t) =ᶠ[𝓝 T]
      (fun t : ℝ => largePairK1 p r C κ t * largePairF p r C κ t) := by
    filter_upwards [Ioo_mem_nhds hT hT1, hHne, hRne, hDpos] with t ht hHt hRt hdt
    exact largePairK1_weighted_derivative hp0 ht.1 ht.2 hHt hRt hdt
  have hKc2 := contDiffAt_largePairK1 2 (r := r) (C := C) (κ := κ) hp0 hT hT1 hR.ne' hd.ne'
  have hKdiff := (hKc2.differentiableAt (by norm_num)).hasDerivAt
  have hKdc1 : ContDiffAt ℝ 1 (deriv (largePairK1 p r C κ)) T :=
    hKc2.derivWithin (by norm_num)
  have hKddiff := hKdc1.differentiableAt_one.hasDerivAt
  have hn := differentiableAt_largePairN hp0 hT hT1 hH.ne'
  have hm := differentiableAt_largePairM hp0 hT hT1 hR.ne'
  have hl := differentiableAt_largePairL hp0 hT hT1 hd.ne'
  have hFdiff := (((differentiableAt_const (c := p - 2)).add
    ((differentiableAt_const (c := (2 : ℝ))).mul hn)).sub hm).sub
      ((differentiableAt_const (c := (2 : ℝ))).mul hl)
  change DifferentiableAt ℝ (largePairF p r C κ) T at hFdiff
  have hleft := (hasDerivAt_id T).mul hKddiff
  change HasDerivAt (fun t : ℝ => t * deriv (largePairK1 p r C κ) t) _ T at hleft
  have hright := hKdiff.mul hFdiff.hasDerivAt
  change HasDerivAt (fun t : ℝ => largePairK1 p r C κ t * largePairF p r C κ t) _ T at hright
  have he' := he.deriv_eq
  rw [hleft.deriv, hright.deriv] at he'
  simp only [hzero, hFzero, one_mul, mul_zero, zero_mul, zero_add, id_eq] at he'
  have hprod : 0 < T * deriv (deriv (largePairK1 p r C κ)) T := by
    rw [he']
    exact mul_pos hKpos hFp
  exact pos_of_mul_pos_right hprod hT.le

end HlawkaSchatten.AboveExponent
