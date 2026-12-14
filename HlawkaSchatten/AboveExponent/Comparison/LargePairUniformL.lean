/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBaseProduct
public import HlawkaSchatten.AboveExponent.Comparison.LargePairChart

/-! # Uniform control of the actual logarithmic denominator slope

The original positive denominator at Q propagates to the entire closed
interval. Both factors in the denominator of L stay above their Q values.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The actual denominator is nondecreasing on the positive-base chart. -/
theorem largePairD_mono {p r κ x y : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hx : 0 < x) (hy1 : y < 1) (hxy : x ≤ y) :
    largePairD p r κ x ≤ largePairD p r κ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
  have hbX := largePairB_pos hp hx hx1
  have hbY := largePairB_pos hp hy hy1
  have hb : largePairB p y ≤ largePairB p x := by
    apply Real.rpow_le_rpow
      (sub_nonneg.mpr (Real.rpow_lt_one hy.le hy1 hp).le)
    · exact sub_le_sub_left (Real.rpow_le_rpow hx.le hxy hp.le) 1
    · exact one_div_nonneg.mpr hp.le
  have hv : largePairV p r y ≤ largePairV p r x := by
    dsimp only [largePairV]
    apply (div_le_div_iff₀ hy hx).2
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb hr) hx.le
    have h2 := mul_le_mul_of_nonneg_left hxy (mul_nonneg hbX.le hr)
    exact h1.trans h2
  have hh := mul_le_mul_of_nonneg_left hv hκ
  dsimp only [largePairD]
  linarith only [hh]

/-- The original Q guard supplies positivity and the uniform actual L(T)<=L(Q) bound. -/
theorem largePairL_uniform {p r κ V T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V)
    (hdQ : 0 < largePairD p r κ (3 / 10)) :
    0 < largePairD p r κ T ∧
      0 ≤ largePairL p r κ T ∧ largePairL p r κ T ≤ largePairL p r κ (3 / 10) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTV, hVU]
  have hQ0 : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hd := largePairD_mono hp0 hr hκ hQ0 hT1 hT
  have hdT : 0 < largePairD p r κ T := lt_of_lt_of_le hdQ hd
  have hSQ : 0 < (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) :=
    mul_pos hQ0 (Real.rpow_pos_of_pos (largePairB_pos hp0 hQ0 hQ1) _)
  have hST : 0 < T * largePairB p T ^ (p - 1) :=
    mul_pos hT0 (Real.rpow_pos_of_pos (largePairB_pos hp0 hT0 hT1) _)
  have hbase := largePair_base_product_lower hp hV hVU hT hTV
  have hden : (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) *
      largePairD p r κ (3 / 10) ≤
      T * largePairB p T ^ (p - 1) * largePairD p r κ T :=
    (mul_le_mul_of_nonneg_right hbase hdQ.le).trans
      (mul_le_mul_of_nonneg_left hd hST.le)
  have hn : 0 ≤ κ * r := mul_nonneg hκ hr
  refine ⟨hdT, div_nonneg hn (mul_nonneg hST.le hdT.le), ?_⟩
  dsimp only [largePairL]
  apply (div_le_div_iff₀ (mul_pos hST hdT) (mul_pos hSQ hdQ)).2
  exact mul_le_mul_of_nonneg_left hden hn

end HlawkaSchatten.AboveExponent
