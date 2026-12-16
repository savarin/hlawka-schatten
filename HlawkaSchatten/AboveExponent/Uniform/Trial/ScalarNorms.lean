/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarValues

/-! Exact powered and unpowered cyclic scalar identities, including the closed zero-root endpoint. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def scalarInputRoot (p r : ℝ) : ℝ := scalarInputBase p r ^ (1 / p)
noncomputable def scalarPairRoot (p r : ℝ) : ℝ := scalarPairBase p r ^ (1 / p)
noncomputable def scalarReferenceA (p : ℝ) : ℝ := (3 : ℝ) ^ (-1 / p)
noncomputable def scalarReferenceU (p r : ℝ) : ℝ := scalarInputBase p r ^ (-1 / p)
noncomputable def scalarReferenceC (p r : ℝ) : ℝ := scalarPairBase p r ^ (-1 / p)

theorem scalar_nonnegative_power_pred {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    x ^ p = x * x ^ (p - 1) := by
  rw [show p = (p - 1) + 1 by ring,
    Real.rpow_add_of_nonneg hx (show 0 ≤ p - 1 by linarith) (by norm_num), Real.rpow_one]
  ring

theorem scalar_root_times_power {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    z ^ (1 / p) = z * z ^ (-scalarTrialGamma p) := by
  calc
    z ^ (1 / p) = z ^ (1 + -scalarTrialGamma p) := by
      congr 1
      dsimp only [scalarTrialGamma]
      field_simp [hp.ne']
      <;> ring
    _ = z ^ (1 : ℝ) * z ^ (-scalarTrialGamma p) := Real.rpow_add hz _ _
    _ = _ := by rw [Real.rpow_one]

theorem scalar_negative_root_pred {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    (z ^ (-1 / p)) ^ (p - 1) = z ^ (-scalarTrialGamma p) := by
  rw [← Real.rpow_mul hz.le]
  congr 1
  dsimp only [scalarTrialGamma]
  field_simp [hp.ne']
  <;> ring

theorem scalar_root_pred_inverse {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    1 / (z ^ (1 / p)) ^ (p - 1) = z ^ (-scalarTrialGamma p) := by
  rw [← Real.rpow_mul hz.le, one_div, ← Real.rpow_neg hz.le]
  congr 1
  dsimp only [scalarTrialGamma]
  field_simp [hp.ne']
  <;> ring

theorem scalarReference_power_bindings {p r : ℝ} (hp : 0 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarReferenceA p ^ (p - 1) = scalarAPower p ∧
      scalarReferenceU p r ^ (p - 1) = scalarUPower p r ∧
      scalarReferenceC p r ^ (p - 1) = scalarCPower p r := by
  rcases scalarTrial_positive hr0 hr15 with ⟨_ht, hM, hN, _ha, _hu, _hc⟩
  exact ⟨scalar_negative_root_pred hp (by norm_num),
    scalar_negative_root_pred hp hM, scalar_negative_root_pred hp hN⟩

theorem scalarAPower_eq {p : ℝ} (hp : 0 < p) :
    scalarAPower p = (3 : ℝ) ^ (1 / p) / 3 := by
  have he : -scalarTrialGamma p = 1 / p - 1 := by
    dsimp only [scalarTrialGamma]
    field_simp [hp.ne']
    <;> ring
  dsimp only [scalarAPower]
  rw [he, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]

/-- These are the two exact Euler norm identities used in the cost/slope implication. -/
theorem scalarRoot_euler_bindings {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarInputRoot p r = (2 + scalarTrialParameter r * scalarTrialT p r) * scalarUPower p r ∧
      scalarPairRoot p r = (1 + 2 * r * scalarTrialR p r) * scalarCPower p r := by
  rcases scalarTrial_positive hr0 hr15 with ⟨ht, hM, hN, _ha, _hu, _hc⟩
  have hp0 : 0 < p := by linarith
  constructor
  · rw [scalarInputRoot, scalar_root_times_power hp0 hM]
    dsimp only [scalarInputBase, scalarUPower, scalarTrialT]
    simp only [scalar_nonnegative_power_pred hp ht.le]
  · rw [scalarPairRoot, scalar_root_times_power hp0 hN]
    dsimp only [scalarPairBase, scalarCPower, scalarTrialR]
    simp only [scalar_nonnegative_power_pred hp hr0]
    ring

/-- The certificate's `t*T` and `r*R` form is exactly the same scalar equation. -/
theorem scalarTrialPhi_expanded {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarTrialPhi p r =
      (1 - ((2 + scalarTrialParameter r * scalarTrialT p r) / 3) ^ scalarTrialGamma p) *
          (1 - scalarTrialR p r) / (1 + scalarTrialT p r) - scalarTrialR p r +
        (2 * (3 : ℝ) ^ (1 / p) / 3) *
          (1 + 2 * r * scalarTrialR p r) ^ scalarTrialGamma p - 1 := by
  have ht := (scalarTrial_positive (p := p) hr0 hr15).1
  dsimp only [scalarTrialPhi, stationaryScalarPhi, scalarTrialW, scalarTrialDeltaFactor,
    scalarInputBase, scalarPairBase, scalarTrialT, scalarTrialR]
  simp only [scalar_nonnegative_power_pred hp ht.le, scalar_nonnegative_power_pred hp hr0]
  ring

end HlawkaSchatten.AboveExponent.Uniform
