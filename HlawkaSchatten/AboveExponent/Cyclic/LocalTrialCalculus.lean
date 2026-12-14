/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Cyclic.LocalTrial
public import Mathlib.Analysis.Convex.Deriv

/-! # The actual lower line and endpoint slopes of a local cyclic trial -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set

theorem cyclicA_hasDerivAt {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    HasDerivAt (cyclicA p) (t ^ (p - 1) / cyclicA p t ^ (p - 1)) t := by
  have hp0 : 0 < p := by linarith
  have hbase : 0 < t ^ p + 2 := by positivity
  have hd := (((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')).add_const 2).rpow_const
    (p := 1 / p) (Or.inl hbase.ne')
  dsimp only [id] at hd
  have he : (cyclicA p t ^ (p - 1))⁻¹ = (t ^ p + 2) ^ (1 / p - 1) := by
    unfold cyclicA
    rw [← Real.rpow_mul hbase.le, ← Real.rpow_neg hbase.le]
    congr 1
    field_simp [hp0.ne']
    <;> ring
  rw [div_eq_mul_inv, he]
  unfold cyclicA
  convert! hd using 1
  field_simp [hp0.ne']
  <;> ring

private theorem local_norm_eq_A {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (![t, 1, 1] : Fin 3 → ℝ) = cyclicA p t := by
  simp [lpNorm, cyclicA, Fin.sum_univ_three, Real.norm_eq_abs, abs_of_nonneg ht, add_assoc]
  norm_num

theorem convexOn_cyclicA_nonnegative {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Ici 0) (cyclicA p) := by
  have hp0 : 0 < p := by linarith
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have he : (![a * x + b * y, 1, 1] : Fin 3 → ℝ) =
      a • (![x, 1, 1] : Fin 3 → ℝ) + b • (![y, 1, 1] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hab]
  change cyclicA p (a * x + b * y) ≤ a * cyclicA p x + b * cyclicA p y
  rw [← local_norm_eq_A hxy, he]
  calc
    _ ≤ lpNorm p (a • (![x, 1, 1] : Fin 3 → ℝ)) +
        lpNorm p (b • (![y, 1, 1] : Fin 3 → ℝ)) := lpNorm_add hp _ _
    _ = _ := by rw [lpNorm_smul hp0, lpNorm_smul hp0,
      abs_of_nonneg ha, abs_of_nonneg hb, local_norm_eq_A hx, local_norm_eq_A hy]

theorem cyclicA_tangent_lower {p A t : ℝ} (hp : 2 < p) (hA : 0 < A)
    (hAt : A ≤ t) :
    cyclicA p A + (A ^ (p - 1) / cyclicA p A ^ (p - 1)) * (t - A) ≤ cyclicA p t := by
  by_cases he : t = A
  · subst t
    simp only [sub_self, mul_zero, add_zero, le_refl]
  have hAt' : A < t := lt_of_le_of_ne hAt (Ne.symm he)
  have h := (convexOn_cyclicA_nonnegative (show 1 ≤ p by linarith)).le_slope_of_hasDerivAt
    hA.le (hA.le.trans hAt) hAt' (cyclicA_hasDerivAt hp hA)
  rw [slope_def_field] at h
  have hh := (le_div_iff₀ (sub_pos.mpr hAt')).mp h
  linarith only [hh]

theorem cyclicB_antitone_below_one {p A t : ℝ} (hp : 0 < p)
    (hAt : A ≤ t) (ht : t ≤ 1) : cyclicB p t ≤ cyclicB p A := by
  have hbase : |1 - t| ^ p ≤ |1 - A| ^ p := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t),
      abs_of_nonneg (by linarith : 0 ≤ 1 - A)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hp.le
  unfold cyclicB
  apply Real.rpow_le_rpow (by positivity) _ (one_div_nonneg.mpr hp.le)
  linarith only [hbase]

theorem cyclicCost_lower_line {p A t ell : ℝ} (hp : 2 < p) (hA : 0 < A)
    (hAt : A ≤ t) (ht : t ≤ 1) (hell : ell ≤ 2) :
    (2 - ell) * (cyclicA p A + (A ^ (p - 1) / cyclicA p A ^ (p - 1)) * (t - A)) +
      ell * (3 : ℝ) ^ (1 / p) * (2 - t) / 3 - cyclicB p A ≤ cyclicCostPerInput p ell t := by
  have hm := mul_le_mul_of_nonneg_left (cyclicA_tangent_lower hp hA hAt) (sub_nonneg.mpr hell)
  have hb := cyclicB_antitone_below_one (show 0 < p by linarith) hAt ht
  unfold cyclicCostPerInput
  linarith only [hm, hb]

theorem cyclicCostSlope_antitone_weight {p t ell m : ℝ} (ht : 0 < t) (hem : ell ≤ m) :
    cyclicCostSlope p m t ≤ cyclicCostSlope p ell t := by
  have hX : 0 ≤ t ^ (p - 1) / cyclicA p t ^ (p - 1) :=
    div_nonneg (Real.rpow_nonneg ht.le _)
      (Real.rpow_nonneg (cyclicA_pos ht.le).le _)
  have hc : 0 ≤ (3 : ℝ) ^ (1 / p) / 3 := by positivity
  have h := mul_nonneg (sub_nonneg.mpr hem) (add_nonneg hX hc)
  apply sub_nonneg.mp
  convert! h using 1 <;> unfold cyclicCostSlope <;> ring

theorem cyclicCostSlope_one {p : ℝ} (hp : 2 < p) (m : ℝ) :
    cyclicCostSlope p m 1 = 2 * (1 - m) * ((3 : ℝ) ^ (1 / p) / 3) := by
  have hp0 : 0 < p := by linarith
  have hA : cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by norm_num [cyclicA]
  have he : (((3 : ℝ) ^ (1 / p)) ^ (p - 1))⁻¹ = (3 : ℝ) ^ (1 / p) / 3 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have hexp : -(1 / p * (p - 1)) = 1 / p - 1 := by field_simp [hp0.ne']; ring
    rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  unfold cyclicCostSlope powerGradient
  simp only [hA, Real.one_rpow, sub_self, abs_zero, mul_zero, zero_div, add_zero, mul_one]
  rw [div_eq_mul_inv, he]
  ring

end HlawkaSchatten.AboveExponent
