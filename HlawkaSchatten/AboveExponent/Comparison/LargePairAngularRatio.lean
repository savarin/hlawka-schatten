/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairUniformR

/-! # The actual angular ratio decreases throughout the original chart -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

private theorem product_deriv_nonneg {p x : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hx : 0 < x) (hxU : x ≤ 7 / 10) :
    0 ≤ deriv (fun t : ℝ => t ^ (p - 2) * largePairB p t) x := by
  have hp0 : 0 < p := by linarith only [hp]
  have hx1 : x < 1 := by linarith only [hxU]
  have hb := largePairB_pos hp0 hx hx1
  have hd := ((hasDerivAt_id x).rpow_const (p := p - 2) (Or.inl hx.ne')).mul
    (hasDerivAt_largePairB hp0 hx hx1)
  simp only [id_eq, one_mul] at hd
  change HasDerivAt (fun t : ℝ => t ^ (p - 2) * largePairB p t) _ x at hd
  have hw : x * x ^ (p - 2 - 1) = x ^ (p - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hbder := largePairB_log_derivative hp0 hx hx1
  have he : x * deriv (fun t : ℝ => t ^ (p - 2) * largePairB p t) x =
      (p - 2 - x ^ p / (1 - x ^ p)) * (x ^ (p - 2) * largePairB p x) := by
    rw [hd.deriv]
    calc
      _ = (p - 2) * (x * x ^ (p - 2 - 1)) * largePairB p x +
          x ^ (p - 2) * (x * deriv (largePairB p) x) := by
            rw [(hasDerivAt_largePairB hp0 hx hx1).deriv]
            ring
      _ = _ := by rw [hw, hbder]; ring
  have ha := largePair_base_drift_lt_beta hp hx hxU
  have hn : 0 ≤ x * deriv (fun t : ℝ => t ^ (p - 2) * largePairB p t) x := by
    rw [he]
    exact mul_nonneg (by linarith only [ha])
      (mul_nonneg (Real.rpow_nonneg hx.le _) hb.le)
  exact nonneg_of_mul_nonneg_right hn hx

/-- The original Q angular ratio bounds its actual value at every point of the closed chart. -/
theorem largePair_angular_ratio_uniform {p r T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hr : 0 ≤ r) (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    (r / T) ^ (p - 2) / largePairB p T ≤
      (r / (3 / 10 : ℝ)) ^ (p - 2) / largePairB p (3 / 10) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hdiff {x : ℝ} (hx : x ∈ Icc (3 / 10 : ℝ) T) :
      DifferentiableAt ℝ (fun t : ℝ => t ^ (p - 2) * largePairB p t) x := by
    have hx0 : 0 < x := by linarith only [hx.1]
    have hx1 : x < 1 := by linarith only [hx.2, hTU]
    exact (((hasDerivAt_id x).rpow_const (p := p - 2) (Or.inl hx0.ne')).mul
      (hasDerivAt_largePairB hp0 hx0 hx1)).differentiableAt
  have hm : MonotoneOn (fun t : ℝ => t ^ (p - 2) * largePairB p t) (Icc (3 / 10 : ℝ) T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hdiff hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff (interior_subset hx)).differentiableWithinAt)
    intro x hx
    have hh := interior_subset hx
    exact product_deriv_nonneg hp (by linarith only [hh.1]) (hh.2.trans hTU)
  have hprod := hm ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [Real.div_rpow hr hT0.le, Real.div_rpow hr hQ.le, div_div, div_div]
  apply (div_le_div_iff₀
    (mul_pos (Real.rpow_pos_of_pos hT0 _) (largePairB_pos hp0 hT0 hT1))
    (mul_pos (Real.rpow_pos_of_pos hQ _) (largePairB_pos hp0 hQ hQ1))).2
  exact mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hr _)

end HlawkaSchatten.AboveExponent
