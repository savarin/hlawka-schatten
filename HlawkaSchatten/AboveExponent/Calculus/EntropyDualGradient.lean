/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyMomentInterpolation
public import HlawkaSchatten.AboveExponent.Calculus.EntropyInterpolationCoefficient

/-!
# The original dual norm of the actual entropy gradient

The scalar powers and the actual normalized probability vector are
transported internally. The zero vector and every zero coordinate remain.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem entropy_powerGradient_abs {p : ℝ} (hp : 1 < p) (y : ℝ) :
    |powerGradient p y| = |y| ^ (p - 1) := by
  by_cases hy : y = 0
  · subst y
    simp only [powerGradient_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hypos : 0 < |y| := abs_pos.mpr hy
    rw [powerGradient, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    nth_rw 2 [← Real.rpow_one |y|]
    rw [← Real.rpow_add hypos]
    congr 1
    ring

/-- The original dual-gradient bound keeps every signed vector, including zero. -/
theorem centeredEntropyGradient_dual_bound {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (x : Fin 3 → ℝ) :
    lpNorm (p / (p - 1)) (centeredEntropyGradient p x) ≤ (13 / 20 : ℝ) * p + 53 / 100 := by
  have hp1 : 1 < p := by linarith only [hp.1]
  have hp0 : 0 < p := by linarith only [hp1]
  have hpden : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hpden
  by_cases hx : x = 0
  · subst x
    have hg : centeredEntropyGradient p (0 : Fin 3 → ℝ) = 0 := by
      ext i
      simp only [centeredEntropyGradient, Pi.zero_apply, zero_div, powerGradient_zero,
        mul_zero, zero_mul]
    rw [hg, lpNorm_zero hq0]
    linarith only [hp.1]
  obtain ⟨hr, hs⟩ := normalizedPowerMass_probability hp0 hx
  let r := normalizedPowerMass p x
  let v : Fin 3 → ℝ := fun i => powerGradient p (x i / lpNorm p x) * entropyGradientScore p r i
  have hG : centeredEntropyGradient p x = p • v := by
    ext i
    simp only [centeredEntropyGradient, v, r, Pi.smul_apply, smul_eq_mul]
    ring
  have hpq : (p - 1) * q = p := by dsimp only [q]; field_simp [hpden.ne']
  have hpow (i : Fin 3) : |powerGradient p (x i / lpNorm p x)| ^ q = r i := by
    rw [entropy_powerGradient_abs hp1, ← Real.rpow_mul (abs_nonneg _), hpq]
    rfl
  have hnorm : lpNorm q v =
      (∑ i, r i * |entropyGradientScore p r i| ^ q) ^ ((p - 1) / p) := by
    have hqi : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hpden.ne', hp0.ne']
    unfold lpNorm
    rw [hqi]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hpow]
  have hLp : lpNorm q v ≤ (33 / 50 : ℝ) * (46 / 33 : ℝ) ^ (2 / p) := by
    rw [hnorm]
    exact entropyGradientScore_Lq hp r hr hs
  rw [hG, lpNorm_smul hq0, abs_of_pos hp0]
  calc
    _ ≤ p * ((33 / 50 : ℝ) * (46 / 33 : ℝ) ^ (2 / p)) :=
      mul_le_mul_of_nonneg_left hLp hp0.le
    _ = (33 / 50 : ℝ) * p * (46 / 33 : ℝ) ^ (2 / p) := by ring
    _ ≤ (13 / 20 : ℝ) * p + 53 / 100 := entropyGradient_interpolationCoefficient hp

end HlawkaSchatten.AboveExponent
