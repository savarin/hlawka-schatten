/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PairChart
public import HlawkaSchatten.AboveExponent.Comparison.LargePairPhysicalScale

/-! # The original large-pair comparison for the actual signed unit pair -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem normSupportDefect_unit_large_pair_sq_le {p r C V n m : ℝ}
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ 17/4) (hr : 0 < r) (hrU : r < 3/20)
    (hCeq : C = (1+2*r^p)^(-1/p)) (hV : (17/25 : ℝ) ≤ V) (hVU : V ≤ 7/10)
    (hRQ : 0 < largePairR p r C ((2 : ℝ)^(1/p)) (3/10))
    (hdQ : 0 < largePairD p r ((2 : ℝ)^(1/p)) (3/10))
    (hguard : 2*r^(p-1) ≤ (2 : ℝ)^(1/p)*C*(3/10 : ℝ)^(p-1))
    (hLU : largePairL p r ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (v : Fin 3 → ℝ) (hv : powerSum p v = 1) (hb : 0 < v 0)
    (hTQ : (3/10 : ℝ) ≤ pairOffNorm p v) (hTV : pairOffNorm p v ≤ V)
    (hn : 0 < n) (hm : 0 < m) :
    normSupportDefect p (n • v) (m • largePairReference r C)^2 ≤
      (max (largePairK1 p r C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p r C ((2 : ℝ)^(1/p)) V)/m)*
      normSupportDefect p (m • largePairReference r C) (n • v)*
        ((n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT : 0 < pairOffNorm p v := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/10) hTQ
  have hc := unit_pair_large_chart hp0 v hv hb hT
  have hd := unit_pair_chart_data hp0 v hv hb
  have hs := normSupportDefect_large_pair_scaled_sq_le hp hpU hr hrU hCeq rfl hV hVU
    hRQ hdQ hguard hLU hTQ hTV hc.1 hn hm
  have h1 : pairOffNorm p v*(v 1/pairOffNorm p v)-largePairB p (pairOffNorm p v)*r = v 1-r*v 0 := by
    rw [← hd.2.1]
    field_simp [hT.ne']
    <;> ring
  have h2 : pairOffNorm p v*(v 2/pairOffNorm p v)-largePairB p (pairOffNorm p v)*r = v 2-r*v 0 := by
    rw [← hd.2.1]
    field_simp [hT.ne']
    <;> ring
  rw [h1, h2, ← hc.2] at hs
  exact hs

end HlawkaSchatten.AboveExponent
