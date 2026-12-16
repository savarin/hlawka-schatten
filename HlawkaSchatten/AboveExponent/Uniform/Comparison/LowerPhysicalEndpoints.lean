/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PhysicalPayment
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.ProjectedPhysical
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerRegimes
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerInputDiscriminants
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerInputPrices
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceVectors

/-! Both lower-row reflected input endpoints use the chosen trial and internally paid scalar tests. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem lower_trial_input_physical_endpoints {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (i : Fin 3) (X : Fin 3 → ℝ) (hX : ∀ j, 0 ≤ X j)
    (hXp : powerSum (analysisValue Rows.loP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.loP x) (2 - d.multiplier)
        (scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x))
        (scalarInputLength (analysisValue Rows.loP x) d.root) 1
        (scalarInputPrices (scalarReferenceU (analysisValue Rows.loP x) d.root)
          (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) i)
        X (scalarInputUnit (analysisValue Rows.loP x) d.root i) ∧
      uniformPhysicalPayment (analysisValue Rows.loP x) (2 - d.multiplier)
        (scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x))
        (scalarInputLength (analysisValue Rows.loP x) d.root) (19 / 50)
        (scalarInputPrices (scalarReferenceU (analysisValue Rows.loP x) d.root)
          (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) i)
        X (scalarInputUnit (analysisValue Rows.loP x) d.root i) := by
  rcases lower_row_input_regimes hx with ⟨hp, hp3, hkL, hkN, hwL, hwN⟩
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.loP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have hm := scalarInputLength_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15
  have hY := scalarInputUnit_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15 i
  have hYp := scalarInputUnit_powerSum (by linarith only [hp]) d.root_pos.le hr15 i
  have hd0 : 0 < scalarTrialParameter d.root * scalarReferenceU (analysisValue Rows.loP x) d.root :=
    mul_pos hpos.1 hu
  have hmass0 : 0 < (scalarTrialParameter d.root * scalarReferenceU (analysisValue Rows.loP x) d.root) ^
      analysisValue Rows.loP x := Real.rpow_pos_of_pos hd0 _
  have hmass := scalarInputUnit_mass_lower (by linarith only [hp]) d.root_pos.le hr15 i
  have hA : 0 ≤ 2 - d.multiplier := by linarith only [d.multiplier_lt_one]
  have hnorm := lower_row_input_normalized_discriminants hx d.lower_root.le d.root_upper.le
  have hpolyL := lower_discriminant_of_normalized (ne_of_gt (show 0 < analysisValue Rows.loP x by
    linarith only [hp])) hwL.2 hnorm.1
  have hpolyN := upper_discriminant_of_normalized hnorm.2
  have hprices := lower_trial_input_coordinate_prices hx d
  have hprice (n k : ℝ) (h : InputCoordinatePrices (analysisValue Rows.loP x) (2 - d.multiplier)
      (scalarReferenceU (analysisValue Rows.loP x) d.root) (scalarTrialParameter d.root) k n
      (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x)) (j : Fin 3) :
      scalarInputPrices (scalarReferenceU (analysisValue Rows.loP x) d.root)
          (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) i j ≤
        ((2 - d.multiplier) * k / n) *
          scalarInputUnit (analysisValue Rows.loP x) d.root i j ^ (analysisValue Rows.loP x - 2) := by
    by_cases hj : j = i
    · simpa only [scalarInputPrices, scalarInputUnit, if_pos hj] using h.diagonal
    · simpa only [scalarInputPrices, scalarInputUnit, if_neg hj] using h.off_diagonal
  have htheta := scalarReferenceTheta_length (p := analysisValue Rows.loP x)
    d.root_pos.le hr15 (analysisValue MainRows.loV x)
  have hratioL : analysisValue MainRows.loV x * 1 =
      scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x) *
        scalarInputLength (analysisValue Rows.loP x) d.root := by simpa only [mul_one] using htheta.symm
  have hratioN : (analysisValue MainRows.loV x / (19 / 50)) * (19 / 50) =
      scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x) *
        scalarInputLength (analysisValue Rows.loP x) d.root := by
    rw [div_mul_cancel₀ _ (by norm_num : (19 / 50 : ℝ) ≠ 0)]
    exact htheta.symm
  exact ⟨projected_physical_lower_paid hp hp3 hwL.1 (hwL.2.trans (by norm_num))
      (by norm_num : (0 : ℝ) < 1) hm hA hratioL hkL hmass0 hpolyL
      _ X _ hX hY hXp hYp hmass (hprice 1 _ hprices.1),
    projected_physical_upper_paid hp hp3 hwN.1 hwN.2
      (by norm_num : (0 : ℝ) < 19 / 50) hm hA hratioN hkN hmass0 hpolyN
      _ X _ hX hY hXp hYp hmass (hprice (19 / 50) _ hprices.2)⟩

theorem lower_trial_input_physical {x n : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (hn : (19 / 50 : ℝ) ≤ n) (hn1 : n ≤ 1) (i : Fin 3) (X : Fin 3 → ℝ)
    (hX : ∀ j, 0 ≤ X j) (hXp : powerSum (analysisValue Rows.loP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.loP x) (2 - d.multiplier)
      (scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x))
      (scalarInputLength (analysisValue Rows.loP x) d.root) n
      (scalarInputPrices (scalarReferenceU (analysisValue Rows.loP x) d.root)
        (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) i)
      X (scalarInputUnit (analysisValue Rows.loP x) d.root i) := by
  have hp := (lower_row_input_regimes hx).1
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hm := scalarInputLength_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.loP x) d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15).2.1 _
  have hparams := lower_main_row_parameters_positive hx
  have hc := scalarInputPrices_positive hu hparams.2.2.1 hparams.2.2.2.1 i
  have htheta := scalarReferenceTheta_length (p := analysisValue Rows.loP x)
    d.root_pos.le hr15 (analysisValue MainRows.loV x)
  have he := lower_trial_input_physical_endpoints hx d i X hX hXp
  exact physical_payment_of_endpoints hp (by norm_num : (0 : ℝ) < 19 / 50) hn hn1 hm htheta
    _ X _ hc hXp (scalarInputUnit_powerSum (by linarith only [hp]) d.root_pos.le hr15 i) he.2 he.1

end HlawkaSchatten.AboveExponent.Uniform
