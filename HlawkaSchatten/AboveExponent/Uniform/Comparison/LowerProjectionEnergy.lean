/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PhysicalProjectionBinding
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerSignedPhysical
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerTotalPhysical
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.RowAllocationBounds
public import HlawkaSchatten.AboveExponent.Comparison.ProjectedEnergy

/-! The lower-row physical curvature and paid allocation control all six actual pair errors. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem lower_trial_projection_energy {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP s) (analysisValue Rows.loL s) (analysisValue Rows.loB s))
    (rows : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (hn : ∀ i, (19 / 50 : ℝ) ≤ n i) (hn1 : ∀ i, n i ≤ 1)
    (hunit : ∀ i, powerSum (analysisValue Rows.loP s) (fun j => rows i j / n i) = 1)
    (hdiag : ∀ i, rows i i ≤ 0) (hoff : ∀ i j, j ≠ i → 0 ≤ rows i j)
    (htotal : ∀ j, 0 ≤ projectionTotal rows j)
    (htotalUnit : powerSum (analysisValue Rows.loP s) (projectionTotal rows) = 1) :
    let p := analysisValue Rows.loP s
    let u := scalarReferenceU p d.root
    let z := analysisValue MainRows.loZ s
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.loV s)
    let reference := cyclicReference p (scalarTrialParameter d.root)
    (1 / (2 * (u * z))) *
        (∑ i, (projectionPairError rows d.root i (projectionNext i) ^ 2 +
          projectionPairError rows d.root i (projectionPrev i) ^ 2)) ≤
      (∑ i, (2 - d.multiplier) * (normSupportDefect p (rows i) (reference i) -
        theta * normSupportDefect p (reference i) (rows i))) +
      d.multiplier * (normSupportDefect p (projectionTotal rows) (scalarTotalUnit p) -
        theta * normSupportDefect p (scalarTotalUnit p) (projectionTotal rows)) := by
  let p := analysisValue Rows.loP s
  let u := scalarReferenceU p d.root
  let z := analysisValue MainRows.loZ s
  let md := analysisValue MainRows.loMD s
  let mo := analysisValue MainRows.loMO s
  let mw := analysisValue MainRows.loMW s
  let hcap := analysisValue MainRows.loHPlus s
  let theta := scalarReferenceTheta p d.root (analysisValue MainRows.loV s)
  let reference := cyclicReference p (scalarTrialParameter d.root)
  let inputEnergy := fun i => (2 - d.multiplier) *
    (normSupportDefect p (rows i) (reference i) - theta * normSupportDefect p (reference i) (rows i))
  let totalEnergy := d.multiplier * (normSupportDefect p (projectionTotal rows) (scalarTotalUnit p) -
    theta * normSupportDefect p (scalarTotalUnit p) (projectionTotal rows))
  change (1 / (2 * (u * z))) *
    (∑ i, (projectionPairError rows d.root i (projectionNext i) ^ 2 +
      projectionPairError rows d.root i (projectionPrev i) ^ 2)) ≤ (∑ i, inputEnergy i) + totalEnergy
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hu : 0 < u := Real.rpow_pos_of_pos (scalarTrial_positive (p := p) d.root_pos.le hr15).2.1 _
  have hparams := lower_main_row_parameters_positive hs
  have hz : 0 < z := hparams.2.1
  have hmd : 0 < md := hparams.2.2.1
  have hmo : 0 < mo := hparams.2.2.2.1
  have hmw : 0 < mw := hparams.2.2.2.2
  have halloc := lower_row_allocation_bounds hs d.lower_root.le d.root_upper.le
  have hinput (i : Fin 3) : ∃ f : ℝ,
      let e := fun j => projectionInputError rows n u (scalarTrialParameter d.root * u) i j -
        f * projectionStar u (scalarTrialParameter d.root * u) i j
      (md / u) * e i ^ 2 + (mo / u) *
        (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) ≤ inputEnergy i := by
    have hni : 0 < n i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 19 / 50) (hn i)
    have hd : rows i i / n i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) hni.le
    have ho (j : Fin 3) (hji : j ≠ i) : 0 ≤ rows i j / n i := div_nonneg (hoff i j hji) hni.le
    have hpaid := lower_trial_signed_input_physical hs d (hn i) (hn1 i) i
      (fun j => rows i j / n i) hd ho (hunit i)
    exact input_payment_to_projection d.root_pos.le hr15 rows n i hni hpaid
  have htotalPaid := lower_trial_total_physical hs d (projectionTotal rows) htotal htotalUnit
  have htotalBound : ∃ gamma : ℝ, (mw / u) *
      (∑ j, (projectionTotalError rows (scalarReferenceA p) j - gamma) ^ 2) ≤ totalEnergy :=
    total_payment_to_projection rows htotalPaid
  have he := projected_physical_energy rows n inputEnergy
    (u := u) (d := scalarTrialParameter d.root * u) (tau := scalarTrialParameter d.root) (r := d.root)
    (a := scalarReferenceA p) (cd := md / u) (co := mo / u) (D := u * z)
    (M := uniformAllocationMass u z mo hcap) (cw := mw / u) (totalEnergy := totalEnergy)
    rfl (by dsimp only [scalarTrialParameter]; ring)
    (div_pos hmd hu) (div_pos hmo hu) (mul_pos hu hz) halloc.mass_positive (div_pos hmw hu)
    halloc.input_price.le halloc.skew_price hinput htotalBound
  have hcoefficient := halloc.coefficient
  change min (1 / (2 * (u * z)))
    (1 / ((3 / 2 : ℝ) / (mw / u) + 2 / uniformAllocationMass u z mo hcap)) =
      1 / (2 * (u * z)) at hcoefficient
  simpa only [projectionCoefficient, hcoefficient] using he

end HlawkaSchatten.AboveExponent.Uniform
