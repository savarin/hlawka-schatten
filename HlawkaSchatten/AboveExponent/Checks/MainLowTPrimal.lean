/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowTIdentity
public import HlawkaSchatten.AboveExponent.Checks.MainLowActualPowers
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionEndpoints

/-!
# Original LOW T primal and projected endpoint score

The capped canonical score is exactly the original projection score at
every closed endpoint. The same projected entries are used in each term.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original curve equals the reciprocal power of its exact endpoint entry, including axes. -/
theorem low_curve_endpoint_reconstruction {s G rho : ℝ} (hs : 0 < s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 ≤ rho) :
    tProjectionCurve s G (rho ^ (1 / s)) = tEndpointPower rho G ^ (1 / s) ∧
      tProjectionCurve s G (rho ^ (1 / s)) ^ (s + 1) =
        tEndpointPower rho G ^ (1 + 1 / s) := by
  have he := tProjectionCurve_endpoint_power hs hG hrho
  have hn : 0 ≤ tProjectionCurve s G (rho ^ (1 / s)) := by
    unfold tProjectionCurve
    exact Real.rpow_nonneg (add_nonneg hG.1
      (mul_nonneg (sub_nonneg.mpr hG.2) (Real.rpow_nonneg (Real.rpow_nonneg hrho _) _))) _
  have h := low_actual_power_reconstruction hs hn
  rw [he] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The canonical endpoint primal is exactly the original projected T score, with no replacement rows. -/
theorem LowParameters.tEndpointPrimal_eq_projection (P : LowParameters) {s rho : ℝ}
    (hs : 0 < s) (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (G : Fin 3 → ℝ)
    (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1) :
    P.tEndpointPrimal (1 / s) rho G =
      tProjectionScore s (s + 1) G (fun j => (P.C j.castSucc 2 : ℝ))
        (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ) (rho ^ (1 / s)) := by
  have hH : rho ^ (1 / s) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hrho.1 _, Real.rpow_le_one hrho.1 hrho.2 (one_div_nonneg.mpr hs.le)⟩
  have hc (j : Fin 3) := low_curve_endpoint_reconstruction hs (hG j) hrho.1
  have hcap (j : Fin 3) : min 1 (tEndpointPower rho (G j) ^ (1 + 1 / s)) =
      tProjectionCurve s (G j) (rho ^ (1 / s)) ^ (s + 1) := by
    rw [← (hc j).2]
    exact min_eq_right (Real.rpow_le_one (tProjectionCurve_mem hs (hG j) hH).1
      (tProjectionCurve_mem hs (hG j) hH).2 (by linarith only [hs]))
  unfold LowParameters.tEndpointPrimal tProjectionScore
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← (hc j).1, hcap j]

end HlawkaSchatten.AboveExponent.Checks.MainLow
