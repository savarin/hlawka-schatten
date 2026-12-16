/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.RowAllocationFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.Allocation
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms
public import HlawkaSchatten.AboveExponent.Uniform.Trial.MonotoneScalars
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoAllocation1
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoM
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoAllocation2
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpAllocation1
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpM
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpAllocation2

/-! All cleared signs are paid internally before the physical allocation is used. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

structure PhysicalAllocationBounds (u z md mo mw tau h hcap : ℝ) : Prop where
  input_price : 1 / (md / u) + tau ^ 2 / (2 * (mo / u)) < u * z
  mass_positive : 0 < uniformAllocationMass u z mo hcap
  skew_price : h ^ 2 / (u * z) + uniformAllocationMass u z mo hcap ≤ 2 * (mo / u)
  total_reserve : (3 / 2 : ℝ) / (mw / u) + 2 / uniformAllocationMass u z mo hcap < 2 * (u * z)
  coefficient : min (1 / (2 * (u * z)))
    (1 / ((3 / 2 : ℝ) / (mw / u) + 2 / uniformAllocationMass u z mo hcap)) = 1 / (2 * (u * z))

theorem lower_row_allocation_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.loL x) ≤ r) (hrU : r ≤ analysisValue Rows.loB x) :
    PhysicalAllocationBounds (scalarReferenceU (analysisValue Rows.loP x) r)
      (analysisValue MainRows.loZ x) (analysisValue MainRows.loMD x)
      (analysisValue MainRows.loMO x) (analysisValue MainRows.loMW x)
      (scalarTrialParameter r) (1 + 2 * r) (analysisValue MainRows.loHPlus x) := by
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.loL x)).trans hrL
  have hcap := (lower_row_bracket_domain hx).2.2
  have hr15 : r ≤ 3 / 20 := by linarith only [hrU, hcap]
  have hu : 0 < scalarReferenceU (analysisValue Rows.loP x) r :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := analysisValue Rows.loP x) hr0 hr15).2.1 _
  have hpos := lower_main_row_parameters_positive hx
  have hz := hpos.2.1
  have hd := hpos.2.2.1
  have ho := hpos.2.2.2.1
  have hw := hpos.2.2.2.2
  have hfml := lower_row_allocation_formulas x
  have h1 := Certificates.Main.LoAllocation1.positive hx
  rw [hfml.2.2.1] at h1
  have h1' : 2 * analysisValue MainRows.loMD x * analysisValue MainRows.loMO x *
      analysisValue MainRows.loZ x > 2 * analysisValue MainRows.loMO x +
      analysisValue MainRows.loMD x * analysisValue Rows.loTH x ^ 2 := by nlinarith only [h1]
  have hm := Certificates.Main.LoM.positive hx
  change 0 < analysisValue MainRows.loReserve x at hm
  rw [hfml.2.1] at hm
  have h2 := Certificates.Main.LoAllocation2.positive hx
  rw [hfml.2.2.2, hfml.2.1] at h2
  have h2' : (4 * analysisValue MainRows.loZ x * analysisValue MainRows.loMW x - 3) *
      (2 * analysisValue MainRows.loMO x * analysisValue MainRows.loZ x -
        analysisValue MainRows.loHPlus x ^ 2) >
      4 * analysisValue MainRows.loZ x * analysisValue MainRows.loMW x := by nlinarith only [h2]
  have ht0 := (scalarTrial_positive (p := analysisValue Rows.loP x) hr0 hr15).1.le
  have ht := (scalarTrial_parameter_bracket hrL hrU).2
  rw [← (lower_row_parameter_bounds x).2] at ht
  have hh0 : 0 ≤ 1 + 2 * r := by linarith only [hr0]
  have hh : 1 + 2 * r ≤ analysisValue MainRows.loHPlus x := by
    rw [hfml.1]
    linarith only [hrU]
  exact ⟨uniform_allocation_input hu hz hd ho ht0 ht h1',
    uniform_allocation_mass_pos hu hz hm,
    uniform_allocation_skew hu hz hh0 hh,
    uniform_allocation_reserve hu hz hw hm h2',
    uniform_allocation_coefficient hu hz hw hm h2'⟩

theorem upper_row_allocation_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.upL x) ≤ r) (hrU : r ≤ analysisValue Rows.upB x) :
    PhysicalAllocationBounds (scalarReferenceU (analysisValue Rows.upP x) r)
      (analysisValue MainRows.upZ x) (analysisValue MainRows.upMD x)
      (analysisValue MainRows.upMO x) (analysisValue MainRows.upMW x)
      (scalarTrialParameter r) (1 + 2 * r) (analysisValue MainRows.upHPlus x) := by
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.upL x)).trans hrL
  have hcap := (upper_row_bracket_domain hx).2.2
  have hr15 : r ≤ 3 / 20 := by linarith only [hrU, hcap]
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) r :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := analysisValue Rows.upP x) hr0 hr15).2.1 _
  have hpos := upper_main_row_parameters_positive hx
  have hz := hpos.2.1
  have hd := hpos.2.2.1
  have ho := hpos.2.2.2.1
  have hw := hpos.2.2.2.2
  have hfml := upper_row_allocation_formulas x
  have h1 := Certificates.Main.UpAllocation1.positive hx
  rw [hfml.2.2.1] at h1
  have h1' : 2 * analysisValue MainRows.upMD x * analysisValue MainRows.upMO x *
      analysisValue MainRows.upZ x > 2 * analysisValue MainRows.upMO x +
      analysisValue MainRows.upMD x * analysisValue Rows.upTH x ^ 2 := by nlinarith only [h1]
  have hm := Certificates.Main.UpM.positive hx
  change 0 < analysisValue MainRows.upReserve x at hm
  rw [hfml.2.1] at hm
  have h2 := Certificates.Main.UpAllocation2.positive hx
  rw [hfml.2.2.2, hfml.2.1] at h2
  have h2' : (4 * analysisValue MainRows.upZ x * analysisValue MainRows.upMW x - 3) *
      (2 * analysisValue MainRows.upMO x * analysisValue MainRows.upZ x -
        analysisValue MainRows.upHPlus x ^ 2) >
      4 * analysisValue MainRows.upZ x * analysisValue MainRows.upMW x := by nlinarith only [h2]
  have ht0 := (scalarTrial_positive (p := analysisValue Rows.upP x) hr0 hr15).1.le
  have ht := (scalarTrial_parameter_bracket hrL hrU).2
  rw [← (upper_row_parameter_bounds x).2] at ht
  have hh0 : 0 ≤ 1 + 2 * r := by linarith only [hr0]
  have hh : 1 + 2 * r ≤ analysisValue MainRows.upHPlus x := by
    rw [hfml.1]
    linarith only [hrU]
  exact ⟨uniform_allocation_input hu hz hd ho ht0 ht h1',
    uniform_allocation_mass_pos hu hz hm,
    uniform_allocation_skew hu hz hh0 hh,
    uniform_allocation_reserve hu hz hw hm h2',
    uniform_allocation_coefficient hu hz hw hm h2'⟩

end HlawkaSchatten.AboveExponent.Uniform
