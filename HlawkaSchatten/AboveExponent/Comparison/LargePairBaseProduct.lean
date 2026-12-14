/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBasicBounds
public import Mathlib.Analysis.Convex.Jensen

/-! # The uniform lower bound for T b(T)^(p-1)

Its logarithm is concave in X=T^p. The original upper endpoint has
larger product than Q=.30, so the minimum is attained at Q.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

private noncomputable def productLog (p x : ℝ) : ℝ :=
  Real.log x + (p - 1) * Real.log (1 - x)

private theorem productLog_concave {p : ℝ} (hp : 1 ≤ p) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (productLog p) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hl := strictConcaveOn_log_Ioi.concaveOn
  have h1 := hl.2 hx.1 hy.1 ha hb hab
  have h2 := hl.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
  dsimp only [productLog]
  simp only [smul_eq_mul] at h1 h2 ⊢
  have he : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    nlinarith only [hab]
  rw [he] at h2
  have hm := mul_le_mul_of_nonneg_left h2 (by linarith only [hp] : 0 ≤ p - 1)
  nlinarith only [h1, hm]

private theorem productLog_value {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    productLog p (T ^ p) = p * Real.log (T * largePairB p T ^ (p - 1)) := by
  have hb := largePairB_pos hp hT hT1
  have he : Real.log (1 - T ^ p) = p * Real.log (largePairB p T) := by
    rw [← largePairB_rpow hp hT hT1, Real.log_rpow hb]
  dsimp only [productLog]
  rw [he, Real.log_rpow hT, Real.log_mul hT.ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow hb]
  ring

private theorem product_above_left {p Q V T : ℝ} (hp : 1 ≤ p)
    (hQ : 0 < Q) (hV1 : V < 1) (hQT : Q ≤ T) (hTV : T ≤ V)
    (hends : Q * largePairB p Q ^ (p - 1) ≤ V * largePairB p V ^ (p - 1)) :
    Q * largePairB p Q ^ (p - 1) ≤ T * largePairB p T ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT : 0 < T := lt_of_lt_of_le hQ hQT
  have hV : 0 < V := lt_of_lt_of_le hT hTV
  have hT1 : T < 1 := lt_of_le_of_lt hTV hV1
  have hQ1 : Q < 1 := lt_of_le_of_lt hQT hT1
  have hPQ : 0 < Q * largePairB p Q ^ (p - 1) :=
    mul_pos hQ (Real.rpow_pos_of_pos (largePairB_pos hp0 hQ hQ1) _)
  have hPT : 0 < T * largePairB p T ^ (p - 1) :=
    mul_pos hT (Real.rpow_pos_of_pos (largePairB_pos hp0 hT hT1) _)
  have hPV : 0 < V * largePairB p V ^ (p - 1) :=
    mul_pos hV (Real.rpow_pos_of_pos (largePairB_pos hp0 hV hV1) _)
  have hQp : Q ^ p ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hQ _, Real.rpow_lt_one hQ.le hQ1 hp0⟩
  have hVp : V ^ p ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hV _, Real.rpow_lt_one hV.le hV1 hp0⟩
  have hm := (productLog_concave hp).min_le_of_mem_Icc hQp hVp
    ⟨Real.rpow_le_rpow hQ.le hQT hp0.le, Real.rpow_le_rpow hT.le hTV hp0.le⟩
  have hleft : productLog p (Q ^ p) ≤ productLog p (V ^ p) := by
    rw [productLog_value hp0 hQ hQ1, productLog_value hp0 hV hV1]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hPQ hends) hp0.le
  rw [min_eq_left hleft, productLog_value hp0 hQ hQ1, productLog_value hp0 hT hT1] at hm
  have hh := (mul_le_mul_iff_right₀ hp0).mp (by simpa only [mul_comm p] using hm)
  exact (Real.log_le_log_iff hPQ hPT).mp hh

private theorem B_le_one {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ≤ 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  exact (largePairB_tangent hp hT hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT.le _) hp0.le))

/-- On the original complete endpoint interval, T b(T)^(p-1) is bounded below by its Q value. -/
theorem largePair_base_product_lower {p V T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) :
    (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) ≤ T * largePairB p T ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 ≤ p := by linarith only [hp]
  have hs : 0 ≤ p - 1 := by linarith only [hp]
  have hV0 : 0 < V := by linarith only [hV]
  have hV1 : V < 1 := by linarith only [hVU]
  have hQ0 : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hbQ := largePairB_pos hp0 hQ0 hQ1
  have hbV := largePairB_pos hp0 hV0 hV1
  have hSQ : (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) ≤ 3 / 10 := by
    have hh := Real.rpow_le_rpow hbQ.le (B_le_one hp1 hQ0 hQ1) hs
    rw [Real.one_rpow] at hh
    simpa using mul_le_mul_of_nonneg_left hh hQ0.le
  have hVpow : V ^ p < (2 / 5 : ℝ) :=
    (Real.rpow_le_rpow hV0.le hVU hp0.le).trans_lt
      ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 7 / 10)
        (by norm_num : (7 / 10 : ℝ) ≤ 1) hp).trans_lt largePair_fixed_power_bounds.1)
  have hbprod : largePairB p V ^ (p - 1) * largePairB p V = 1 - V ^ p := by
    rw [← Real.rpow_add_one hbV.ne', show p - 1 + 1 = p by ring]
    exact largePairB_rpow hp0 hV0 hV1
  have hbge : 1 - V ^ p ≤ largePairB p V ^ (p - 1) := by
    have hh := mul_le_mul_of_nonneg_left (B_le_one hp1 hV0 hV1) (Real.rpow_nonneg hbV.le (p - 1))
    simpa only [hbprod, mul_one] using hh
  have hSV : (3 / 10 : ℝ) < V * largePairB p V ^ (p - 1) := by
    have hh := mul_le_mul_of_nonneg_left hbge hV0.le
    have hm := mul_nonneg (sub_nonneg.mpr hV) (by linarith only [hVpow] : 0 ≤ 1 - V ^ p)
    nlinarith only [hh, hm, hVpow]
  exact product_above_left hp1 hQ0 hV1 hT hTV (hSQ.trans hSV.le)

end HlawkaSchatten.AboveExponent
