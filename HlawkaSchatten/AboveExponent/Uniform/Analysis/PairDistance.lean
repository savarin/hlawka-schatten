/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairPointBounds
public import HlawkaSchatten.AboveExponent.Comparison.LargePairChart

/-! Positive cleared distance at every required endpoint, without relying on a squared guard. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem pair_distance_endpoint_bound {p r T L U B kh b : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hT : 0 < T) (hT1 : T < 1) (hpoint : PairPointEnclosures p T L U B)
    (hL0 : 0 ≤ L) (hk : (2 : ℝ) ^ (1 / p) ≤ kh) (hcap : kh * b < T) :
    0 < p * T - kh * b * (p - L) ∧
      (p * T - kh * b * (p - L)) / p ≤ T * largePairD p r ((2 : ℝ) ^ (1 / p)) T := by
  have hk0 : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hkh0 : 0 ≤ kh := hk0.le.trans hk
  have hb0 : 0 ≤ b := hr.trans hrb
  have hcap0 := mul_nonneg hkh0 hb0
  have hE : 0 < p * T - kh * b * (p - L) := by
    have hfirst := mul_pos hp (sub_pos.mpr hcap)
    have hlast := mul_nonneg hcap0 hL0
    nlinarith only [hfirst, hlast]
  have hkr := mul_le_mul hk hrb hr hkh0
  have hB0 := (largePairB_pos hp hT hT1).le
  have hprod := mul_le_mul hkr hpoint.base_upper hB0 hcap0
  have hactual : T * largePairD p r ((2 : ℝ) ^ (1 / p)) T =
      T - ((2 : ℝ) ^ (1 / p) * r) * largePairB p T := by
    dsimp only [largePairD, largePairV]
    field_simp [hT.ne']
    <;> ring
  have he : (p * T - kh * b * (p - L)) / p = T - (kh * b) * (1 - L / p) := by
    field_simp [hp.ne']
    <;> ring
  exact ⟨hE, by rw [he, hactual]; linarith only [hprod]⟩

end HlawkaSchatten.AboveExponent.Uniform
