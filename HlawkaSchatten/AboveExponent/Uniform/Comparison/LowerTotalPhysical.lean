/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PhysicalPayment
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.ProjectedPhysical
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerRegimes
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerTotalPrice
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceVectors

/-! The actual chosen lower-row trial pays the total-vector projected physical cost. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem lower_trial_total_physical {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (X : Fin 3 → ℝ) (hX : ∀ j, 0 ≤ X j) (hXp : powerSum (analysisValue Rows.loP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.loP x) d.multiplier
      (scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x)) 1 1
      (fun _j => analysisValue MainRows.loMW x / scalarReferenceU (analysisValue Rows.loP x) d.root)
      X (scalarTotalUnit (analysisValue Rows.loP x)) := by
  have hp : 2 < analysisValue Rows.loP x := (lower_row_input_regimes hx).1
  have hp3 : analysisValue Rows.loP x ≤ 3 := (lower_row_input_regimes hx).2.1
  have hp0 : 0 < analysisValue Rows.loP x := by linarith only [hp]
  have ht := lower_row_total_normalized_discriminant hx d.lower_root.le d.root_upper.le
  have hreg := ht.2.1
  have hpoly := lower_discriminant_of_normalized hp0.ne' hreg.2.le ht.2.2
  have hY (j : Fin 3) : 0 < scalarTotalUnit (analysisValue Rows.loP x) j :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hYp := scalarTotalUnit_powerSum hp0
  have ha : scalarReferenceA (analysisValue Rows.loP x) ^ analysisValue Rows.loP x = 1 / 3 :=
    negative_root_mass hp0 (by norm_num)
  have hmass (j : Fin 3) : (1 / 3 : ℝ) ≤ scalarTotalUnit (analysisValue Rows.loP x) j ^
      analysisValue Rows.loP x := by
    change (1 / 3 : ℝ) ≤ scalarReferenceA (analysisValue Rows.loP x) ^ analysisValue Rows.loP x
    exact ha.symm.le
  have hprice (j : Fin 3) :
      analysisValue MainRows.loMW x / scalarReferenceU (analysisValue Rows.loP x) d.root ≤
        (d.multiplier * analysisValue MainRows.loTotalK x / 1) *
          scalarTotalUnit (analysisValue Rows.loP x) j ^ (analysisValue Rows.loP x - 2) := by
    simpa only [div_one, scalarTotalUnit] using lower_trial_total_coordinate_price hx d
  exact projected_physical_lower_paid hp hp3 hreg.1 (by linarith only [hreg.2])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) d.multiplier_pos.le
    (by ring) ht.1 (by norm_num : (0 : ℝ) < 1 / 3) hpoly
    _ X _ hX hY hXp hYp hmass hprice

end HlawkaSchatten.AboveExponent.Uniform
