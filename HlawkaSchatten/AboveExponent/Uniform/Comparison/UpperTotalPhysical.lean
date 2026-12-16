/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.DirectPhysicalPayment
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.EndpointPriceTransport
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperTotalPrice
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceVectors

/-! The actual upper total-vector physical payment uses its internally paid direct zero endpoint. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem upper_trial_total_physical {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (X : Fin 3 → ℝ) (hX : ∀ j, 0 ≤ X j) (hXp : powerSum (analysisValue Rows.upP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.upP x) d.multiplier
      (scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x)) 1 1
      (fun _j => analysisValue MainRows.upMW x / scalarReferenceU (analysisValue Rows.upP x) d.root)
      X (scalarTotalUnit (analysisValue Rows.upP x)) := by
  have hp3 := (upper_row_input_weight_bounds hx).1
  have hp : 2 < analysisValue Rows.upP x := by linarith only [hp3]
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp3]
  have ha : 0 < scalarReferenceA (analysisValue Rows.upP x) := Real.rpow_pos_of_pos (by norm_num) _
  have hreg := upper_row_direct_regimes hx d.lower_root.le d.root_upper.le
  apply physical_payment_of_direct_curvature
    (w := scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x))
    hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by ring) _ X _ hXp (scalarTotalUnit_powerSum hp0)
  intro j
  have hprice : analysisValue MainRows.upMW x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
      d.multiplier * ((analysisValue Rows.upP x - 1 -
        scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x)) *
          scalarReferenceA (analysisValue Rows.upP x) ^ (analysisValue Rows.upP x - 2) /
            analysisValue Rows.upP x) := by
    convert upper_trial_total_coordinate_price hx d using 1 <;> ring
  simpa only [div_one, scalarTotalUnit] using
    zero_endpoint_price_to_curvature (c := d.multiplier) hp3 hreg.2.2.1.le hreg.2.2.2.le
      (hX j) ha d.multiplier_pos.le hprice

end HlawkaSchatten.AboveExponent.Uniform
