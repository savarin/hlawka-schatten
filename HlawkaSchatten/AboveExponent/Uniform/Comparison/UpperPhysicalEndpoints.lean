/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.DirectPhysicalPayment
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperInputCurvature
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceVectors

/-! Direct upper-row curvature pays both physical input endpoints and every intervening length. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem upper_trial_input_physical_endpoints {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (i : Fin 3) (X : Fin 3 → ℝ) (hX : ∀ j, 0 ≤ X j)
    (hXp : powerSum (analysisValue Rows.upP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x))
        (scalarInputLength (analysisValue Rows.upP x) d.root) 1
        (scalarInputPrices (scalarReferenceU (analysisValue Rows.upP x) d.root)
          (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) i)
        X (scalarInputUnit (analysisValue Rows.upP x) d.root i) ∧
      uniformPhysicalPayment (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x))
        (scalarInputLength (analysisValue Rows.upP x) d.root) (19 / 50)
        (scalarInputPrices (scalarReferenceU (analysisValue Rows.upP x) d.root)
          (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) i)
        X (scalarInputUnit (analysisValue Rows.upP x) d.root i) := by
  have hp3 := (upper_row_input_weight_bounds hx).1
  have hp : 2 < analysisValue Rows.upP x := by linarith only [hp3]
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp3]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hm := scalarInputLength_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15
  have hYp := scalarInputUnit_powerSum (by linarith only [hp]) d.root_pos.le hr15 i
  have hcurv := upper_trial_input_endpoint_curvature hx d
  have htheta := scalarReferenceTheta_length (p := analysisValue Rows.upP x)
    d.root_pos.le hr15 (analysisValue MainRows.upV x)
  have hpay (n : ℝ) (hn : 0 < n)
      (h : InputEndpointCurvature (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.upP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.upV x) n (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x)) :
      uniformPhysicalPayment (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x))
        (scalarInputLength (analysisValue Rows.upP x) d.root) n
        (scalarInputPrices (scalarReferenceU (analysisValue Rows.upP x) d.root)
          (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) i)
        X (scalarInputUnit (analysisValue Rows.upP x) d.root i) := by
    have hratio : (analysisValue MainRows.upV x / n) * n =
        scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x) *
          scalarInputLength (analysisValue Rows.upP x) d.root := by
      rw [div_mul_cancel₀ _ hn.ne']
      exact htheta.symm
    apply physical_payment_of_direct_curvature hp hn hm hratio _ X _ hXp hYp
    intro j
    have hXj : X j ∈ Icc (0 : ℝ) 1 :=
      ⟨hX j, nonnegative_unit_coordinate_le_one hp0 X hX hXp j⟩
    by_cases hj : j = i
    · simpa only [scalarInputPrices, scalarInputUnit, if_pos hj] using h.diagonal (X j) hXj
    · simpa only [scalarInputPrices, scalarInputUnit, if_neg hj] using h.off_diagonal (X j) hXj
  exact ⟨hpay 1 (by norm_num) hcurv.1, hpay (19 / 50) (by norm_num) hcurv.2⟩

theorem upper_trial_input_physical {x n : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (hn : (19 / 50 : ℝ) ≤ n) (hn1 : n ≤ 1) (i : Fin 3) (X : Fin 3 → ℝ)
    (hX : ∀ j, 0 ≤ X j) (hXp : powerSum (analysisValue Rows.upP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.upP x) (2 - d.multiplier)
      (scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x))
      (scalarInputLength (analysisValue Rows.upP x) d.root) n
      (scalarInputPrices (scalarReferenceU (analysisValue Rows.upP x) d.root)
        (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) i)
      X (scalarInputUnit (analysisValue Rows.upP x) d.root i) := by
  have hp : 2 < analysisValue Rows.upP x := by
    have hp3 := (upper_row_input_weight_bounds hx).1
    linarith only [hp3]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hm := scalarInputLength_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15).2.1 _
  have hparams := upper_main_row_parameters_positive hx
  have hc := scalarInputPrices_positive hu hparams.2.2.1 hparams.2.2.2.1 i
  have htheta := scalarReferenceTheta_length (p := analysisValue Rows.upP x)
    d.root_pos.le hr15 (analysisValue MainRows.upV x)
  have he := upper_trial_input_physical_endpoints hx d i X hX hXp
  exact physical_payment_of_endpoints hp (by norm_num : (0 : ℝ) < 19 / 50) hn hn1 hm htheta
    _ X _ hc hXp (scalarInputUnit_powerSum (by linarith only [hp]) d.root_pos.le hr15 i) he.2 he.1

end HlawkaSchatten.AboveExponent.Uniform
