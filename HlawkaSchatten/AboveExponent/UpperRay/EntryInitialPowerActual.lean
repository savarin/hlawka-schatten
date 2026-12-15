/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.EntryInitialPowerFixed
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualThetaGeometry
/-! # Original Q5 actual initial off-input upper bound -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem entry_initial_actual_power_budget {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hhead : ∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit m m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| < (69 / 100 : ℝ))
    (i m : Fin 3) (him : i ≠ m) :
    (2 - sharpReciprocal p) * (X.inputUnit i m) ^ (p - 1) ≤ 1 + (69 / 100 : ℝ) ^ (p - 1) := by
  have hp1 : 1 < p := by linarith only [hp]
  have hu : 0 < X.inputUnit i m := by
    have h := (separation_actual_off_input hp X hw hhead hoff i m him).2
    linarith only [h]
  have hm : 0 < X.pairUnit m m :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).trans_le (hhead m)
  have hc1 := (le_abs_self (X.pairUnit m m)).trans (separation_pair_unit_abs_le_one hp X m m)
  have hcp := Real.rpow_le_rpow hm.le hc1 (sub_nonneg.mpr hp1.le)
  rw [Real.one_rpow] at hcp
  have hk : ∃ k : Fin 3, k ≠ m ∧ i ≠ k := by
    fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
  obtain ⟨k, hkm, hik⟩ := hk
  have hBk : X.pairUnit k m ≤ (69 / 100 : ℝ) :=
    (le_abs_self _).trans (hoff k m hkm).le
  have hGk := entry_actual_gradient_monotone hp1 hBk
  rw [entry_actual_gradient_pos (by norm_num : (0 : ℝ) < 69 / 100)] at hGk
  have hsum := entry_actual_three_sum (fun j => powerGradient p (X.pairUnit j m)) m i k him hkm hik
  have hstat := entry_actual_stationarity_all hp X i m
  rw [hsum, entry_actual_gradient_pos hu, entry_actual_gradient_pos hm,
    entry_actual_gradient_pos (hw m)] at hstat
  have hlambda := mul_nonneg (sharp_upper_ray_reciprocal hp).1.le
    (Real.rpow_nonneg (hw m).le (p - 1))
  linarith only [hstat, hcp, hGk, hlambda]

theorem entry_initial_actual_input_upper {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hhead : ∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit m m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| < (69 / 100 : ℝ))
    (i m : Fin 3) (him : i ≠ m) :
    X.inputUnit i m ≤ (1087 / 1000 : ℝ) / (2 - sharpReciprocal p) ^ (1 / (p - 1)) := by
  have hu : 0 ≤ X.inputUnit i m := by
    have h := (separation_actual_off_input hp X hw hhead hoff i m him).2
    linarith only [h]
  exact entry_initial_input_upper (by linarith only [hp])
    (by linarith only [(sharp_upper_ray_reciprocal hp).2.2.2]) hu
    (entry_initial_actual_power_budget hp X hw hhead hoff i m him)

end HlawkaSchatten.AboveExponent.UpperRay
