/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.Costs
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairTaylor

/-! # Physical support defects and the anchored norm graph

Positive rescaling of either physical member retains the exact support
normalization. The first member may vanish in the general identities.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Geometry

/-- The homogeneous support defect equals the ordinary norm Bregman defect. -/
theorem normSupportDefect_eq_bregman {p : ℝ} (hp : 2 < p)
    (x y : Fin 3 → ℝ) (hy : 0 < lpNorm p y) :
    normSupportDefect p x y = lpNorm p x - lpNorm p y - normSlope p y (x - y) := by
  have hself : normSlope p y y = lpNorm p y := by
    have hpair : powerPair p y y = powerSum p y := by
      simpa only [powerPair, powerQuad, pow_two, mul_assoc] using powerQuad_self hp y
    unfold normSlope
    rw [powerSum_root_pred (by linarith : 0 < p), hpair,
      powerSum_eq_lpNorm_rpow (by linarith : 0 < p)]
    have he : lpNorm p y ^ p = lpNorm p y ^ (p - 1) * lpNorm p y := by
      rw [← Real.rpow_add_one hy.ne']
      congr 1
      ring
    rw [he]
    simp [(Real.rpow_pos_of_pos hy (p - 1)).ne']
  rw [normSlope_eq_unitGradient hp y y hy] at hself
  rw [normSlope_eq_unitGradient hp y (x - y) hy]
  unfold normSupportDefect
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hself]
  ring

/-- The support direction is invariant under positive scaling, including zero coordinates. -/
theorem normSupportDefect_pos_smul {p b C : ℝ} (hp : 0 < p)
    (hb : 0 < b) (hC : 0 < C) (x y : Fin 3 → ℝ) :
    normSupportDefect p (b • x) (C • y) = b * normSupportDefect p x y := by
  unfold normSupportDefect
  rw [lpNorm_smul hp, lpNorm_smul hp, abs_of_pos hb, abs_of_pos hC]
  simp only [Pi.smul_apply, smul_eq_mul]
  have he (i : Fin 3) : C * y i / (C * lpNorm p y) = y i / lpNorm p y := by
    exact mul_div_mul_left (y i) (lpNorm p y) hC.ne'
  simp_rw [he]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- The exact physical forward graph defect, before any quotient or positive-remainder cancellation. -/
theorem normSupportDefect_graph {p b C : ℝ} (hp : 2 < p)
    (hb : 0 < b) (hC : 0 < C) (x y : Fin 2 → ℝ) :
    let v : Fin 3 → ℝ := ![1, y 0, y 1]
    let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
    normSupportDefect p (b • (![1, x 0, x 1] : Fin 3 → ℝ)) (C • v) =
      b * (lpNorm p (v + h) - lpNorm p v - normSlope p v h) := by
  dsimp only
  let v : Fin 3 → ℝ := ![1, y 0, y 1]
  let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
  have hv : 0 < lpNorm p v := by
    apply lpNorm_pos (by linarith : 0 < p)
    intro he
    have he0 := congrFun he 0
    norm_num [v] at he0
  have he : (![1, x 0, x 1] : Fin 3 → ℝ) = v + h := by
    ext i
    fin_cases i <;> simp [v, h]
  rw [normSupportDefect_pos_smul (by linarith : 0 < p) hb hC,
    normSupportDefect_eq_bregman hp _ _ hv, he]
  have heh : v + h - v = h := by abel
  rw [heh]

end HlawkaSchatten.AboveExponent
