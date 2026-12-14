/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairVectors

/-! # The original signed physical large-pair product comparison

Both support defects are actual three-vector norm defects. The original
two endpoint functions pay the entire chart without an interior subdivision.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The full actual physical large-pair comparison follows from the original two endpoint values. -/
theorem normSupportDefect_large_pair_sq_le {p r C κ V T x y : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) (hunit : |x| ^ p + |y| ^ p = 1) :
    normSupportDefect p (largePairVector p T x y) (largePairReference r C) ^ 2 ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) *
        normSupportDefect p (largePairReference r C) (largePairVector p T x y) *
        ((T * x - largePairB p T * r) ^ 2 + (T * y - largePairB p T * r) ^ 2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 < p := by linarith only [hp]
  have hp2 : 2 ≤ p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTV, hVU]
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  let D := max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V)
  let F := (1 - C ^ (p - 1) * largePairB p T) / T ^ p -
    (C * (r / T)) ^ (p - 1) * (x + y)
  let Z := (x - largePairV p r T) ^ 2 + (y - largePairV p r T) ^ 2
  let Zphys := (T * x - largePairB p T * r) ^ 2 + (T * y - largePairB p T * r) ^ 2
  have hTP : T ^ p = T ^ (p - 1) * T := by
    rw [← Real.rpow_add_one hT0.ne']
    congr 1
    ring
  have hF : normSupportDefect p (largePairVector p T x y) (largePairReference r C) = T ^ p * F := by
    rw [largePair_forward_defect hp1 hr.le hCeq hT0 hT1 hunit]
    dsimp only [F]
    rw [Real.mul_rpow hr.le hC.le, Real.mul_rpow hC.le (div_nonneg hr.le hT0.le),
      Real.div_rpow hr.le hT0.le, hTP]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  have hR : T ^ p * largePairR p r C κ T ≤
      normSupportDefect p (largePairReference r C) (largePairVector p T x y) := by
    have hu := (largePair_unit_offaxis hp2 hunit).2.1
    rw [← hκeq] at hu
    have hh := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT0.le (p - 1)) hr.le) hC.le)
    have he : T ^ p * largePairR p r C κ T =
        1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1) := by
      unfold largePairR
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hT0 p).ne'
    rw [he, largePair_reverse_defect hp1 hr.le hCeq hT0 hT1 hunit]
    nlinarith only [hh]
  have hD : 0 ≤ D := by
    apply le_trans _ (le_max_left _ _)
    unfold largePairK1
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) _)
      (sq_nonneg _)) (mul_nonneg hRQ.le (sq_nonneg _))
  have hpow : T ^ (p + 2) * T ^ (p - 2) = (T ^ p) ^ 2 := by
    rw [← Real.rpow_add hT0, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    ring
  have hplus : T ^ (p + 2) = T ^ p * T ^ (2 : ℕ) := by
    rw [Real.rpow_add hT0, Real.rpow_two]
  have hz : T ^ 2 * Z = Zphys := by
    dsimp only [Z, Zphys, largePairV]
    field_simp [hT0.ne']
    <;> ring
  have hresponse := largePair_unit_response hp hpU hr hrU hCeq hκeq hV hVU hRQ hdQ hguard hLU hT hTV hunit
  change T ^ (p - 2) * F ^ 2 ≤ D * largePairR p r C κ T * Z at hresponse
  have hm := mul_le_mul_of_nonneg_left hresponse (Real.rpow_nonneg hT0.le (p + 2))
  have hleft : T ^ (p + 2) * (T ^ (p - 2) * F ^ 2) = (T ^ p * F) ^ 2 := by
    rw [← mul_assoc, hpow]
    ring
  have hright : T ^ (p + 2) * (D * largePairR p r C κ T * Z) =
      D * (T ^ p * largePairR p r C κ T) * Zphys := by
    rw [hplus, ← hz]
    ring
  rw [hleft, hright, ← hF] at hm
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hD)
    (show 0 ≤ Zphys from add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact hm.trans hbound

end HlawkaSchatten.AboveExponent
