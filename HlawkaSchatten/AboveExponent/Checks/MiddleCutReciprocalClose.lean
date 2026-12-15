/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ClosedTrialFrameDomain
public import HlawkaSchatten.AboveExponent.Checks.ExponentGrid
public import HlawkaSchatten.AboveExponent.Comparison.GlobalClose
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell640V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell641V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell642V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell643V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell644V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell645V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell646V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell647V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell648V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell649V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell650V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell651V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell652V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell653V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell654V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell655V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell656V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell657V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell658V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell659V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell660V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell661V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell662V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell663V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell664V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell665V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell666V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell667V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell668V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell669V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell670V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell671V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell672V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell673V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell674V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell675V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell676V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell677V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell678V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell679V4

/-! # The original closed endpoint cells on [16/5, 17/5]

This is the finite-cell assembly under explicit physical bounds.
The actual floor, signs and angular caps are discharged separately.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem middle_cut_reciprocal_lower_of_physical_bounds {p : ℝ} (hpC : criticalExponent < p)
    (hpLo : (16/5 : ℝ) ≤ p) (hpTop : p ≤ (17/5 : ℝ)) (X : SharpTriple p)
    (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    1/cyclicConstant p ≤ sharpReciprocal p := by
  have hp0 : (640 : ℝ)/200 ≤ p := by convert hpLo using 1 <;> norm_num
  have hp1 : p ≤ (680 : ℝ)/200 := by convert hpTop using 1 <;> norm_num
  obtain ⟨j,hj,hlo,hhi⟩ := closed_scaled_grid_cover (a:=640) (b:=680) (d:=200)
    (by decide) (by decide) hp0 hp1
  rcases Finset.mem_Ico.mp hj with ⟨hj0,hj1⟩
  have hp2 : 2 < p := two_lt_criticalExponent.trans hpC
  interval_cases j
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell640.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell640.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell640.parameters
      (by norm_num [LocalTrialFramesFinal.Cell640.parameters]) (by norm_num [LocalTrialFramesFinal.Cell640.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell640.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell641.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell641.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell641.parameters
      (by norm_num [LocalTrialFramesFinal.Cell641.parameters]) (by norm_num [LocalTrialFramesFinal.Cell641.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell641.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell642.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell642.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell642.parameters
      (by norm_num [LocalTrialFramesFinal.Cell642.parameters]) (by norm_num [LocalTrialFramesFinal.Cell642.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell642.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell643.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell643.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell643.parameters
      (by norm_num [LocalTrialFramesFinal.Cell643.parameters]) (by norm_num [LocalTrialFramesFinal.Cell643.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell643.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell644.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell644.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell644.parameters
      (by norm_num [LocalTrialFramesFinal.Cell644.parameters]) (by norm_num [LocalTrialFramesFinal.Cell644.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell644.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell645.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell645.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell645.parameters
      (by norm_num [LocalTrialFramesFinal.Cell645.parameters]) (by norm_num [LocalTrialFramesFinal.Cell645.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell645.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell646.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell646.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell646.parameters
      (by norm_num [LocalTrialFramesFinal.Cell646.parameters]) (by norm_num [LocalTrialFramesFinal.Cell646.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell646.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell647.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell647.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell647.parameters
      (by norm_num [LocalTrialFramesFinal.Cell647.parameters]) (by norm_num [LocalTrialFramesFinal.Cell647.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell647.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell648.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell648.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell648.parameters
      (by norm_num [LocalTrialFramesFinal.Cell648.parameters]) (by norm_num [LocalTrialFramesFinal.Cell648.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell648.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell649.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell649.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell649.parameters
      (by norm_num [LocalTrialFramesFinal.Cell649.parameters]) (by norm_num [LocalTrialFramesFinal.Cell649.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell649.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell650.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell650.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell650.parameters
      (by norm_num [LocalTrialFramesFinal.Cell650.parameters]) (by norm_num [LocalTrialFramesFinal.Cell650.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell650.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell651.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell651.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell651.parameters
      (by norm_num [LocalTrialFramesFinal.Cell651.parameters]) (by norm_num [LocalTrialFramesFinal.Cell651.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell651.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell652.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell652.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell652.parameters
      (by norm_num [LocalTrialFramesFinal.Cell652.parameters]) (by norm_num [LocalTrialFramesFinal.Cell652.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell652.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell653.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell653.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell653.parameters
      (by norm_num [LocalTrialFramesFinal.Cell653.parameters]) (by norm_num [LocalTrialFramesFinal.Cell653.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell653.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell654.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell654.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell654.parameters
      (by norm_num [LocalTrialFramesFinal.Cell654.parameters]) (by norm_num [LocalTrialFramesFinal.Cell654.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell654.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell655.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell655.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell655.parameters
      (by norm_num [LocalTrialFramesFinal.Cell655.parameters]) (by norm_num [LocalTrialFramesFinal.Cell655.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell655.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell656.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell656.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell656.parameters
      (by norm_num [LocalTrialFramesFinal.Cell656.parameters]) (by norm_num [LocalTrialFramesFinal.Cell656.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell656.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell657.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell657.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell657.parameters
      (by norm_num [LocalTrialFramesFinal.Cell657.parameters]) (by norm_num [LocalTrialFramesFinal.Cell657.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell657.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell658.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell658.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell658.parameters
      (by norm_num [LocalTrialFramesFinal.Cell658.parameters]) (by norm_num [LocalTrialFramesFinal.Cell658.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell658.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell659.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell659.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell659.parameters
      (by norm_num [LocalTrialFramesFinal.Cell659.parameters]) (by norm_num [LocalTrialFramesFinal.Cell659.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell659.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell660.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell660.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell660.parameters
      (by norm_num [LocalTrialFramesFinal.Cell660.parameters]) (by norm_num [LocalTrialFramesFinal.Cell660.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell660.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell661.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell661.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell661.parameters
      (by norm_num [LocalTrialFramesFinal.Cell661.parameters]) (by norm_num [LocalTrialFramesFinal.Cell661.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell661.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell662.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell662.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell662.parameters
      (by norm_num [LocalTrialFramesFinal.Cell662.parameters]) (by norm_num [LocalTrialFramesFinal.Cell662.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell662.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell663.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell663.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell663.parameters
      (by norm_num [LocalTrialFramesFinal.Cell663.parameters]) (by norm_num [LocalTrialFramesFinal.Cell663.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell663.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell664.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell664.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell664.parameters
      (by norm_num [LocalTrialFramesFinal.Cell664.parameters]) (by norm_num [LocalTrialFramesFinal.Cell664.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell664.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell665.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell665.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell665.parameters
      (by norm_num [LocalTrialFramesFinal.Cell665.parameters]) (by norm_num [LocalTrialFramesFinal.Cell665.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell665.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell666.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell666.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell666.parameters
      (by norm_num [LocalTrialFramesFinal.Cell666.parameters]) (by norm_num [LocalTrialFramesFinal.Cell666.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell666.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell667.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell667.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell667.parameters
      (by norm_num [LocalTrialFramesFinal.Cell667.parameters]) (by norm_num [LocalTrialFramesFinal.Cell667.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell667.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell668.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell668.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell668.parameters
      (by norm_num [LocalTrialFramesFinal.Cell668.parameters]) (by norm_num [LocalTrialFramesFinal.Cell668.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell668.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell669.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell669.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell669.parameters
      (by norm_num [LocalTrialFramesFinal.Cell669.parameters]) (by norm_num [LocalTrialFramesFinal.Cell669.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell669.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell670.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell670.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell670.parameters
      (by norm_num [LocalTrialFramesFinal.Cell670.parameters]) (by norm_num [LocalTrialFramesFinal.Cell670.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell670.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell671.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell671.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell671.parameters
      (by norm_num [LocalTrialFramesFinal.Cell671.parameters]) (by norm_num [LocalTrialFramesFinal.Cell671.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell671.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell672.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell672.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell672.parameters
      (by norm_num [LocalTrialFramesFinal.Cell672.parameters]) (by norm_num [LocalTrialFramesFinal.Cell672.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell672.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell673.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell673.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell673.parameters
      (by norm_num [LocalTrialFramesFinal.Cell673.parameters]) (by norm_num [LocalTrialFramesFinal.Cell673.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell673.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell674.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell674.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell674.parameters
      (by norm_num [LocalTrialFramesFinal.Cell674.parameters]) (by norm_num [LocalTrialFramesFinal.Cell674.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell674.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell675.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell675.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell675.parameters
      (by norm_num [LocalTrialFramesFinal.Cell675.parameters]) (by norm_num [LocalTrialFramesFinal.Cell675.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell675.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell676.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell676.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell676.parameters
      (by norm_num [LocalTrialFramesFinal.Cell676.parameters]) (by norm_num [LocalTrialFramesFinal.Cell676.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell676.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell677.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell677.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell677.parameters
      (by norm_num [LocalTrialFramesFinal.Cell677.parameters]) (by norm_num [LocalTrialFramesFinal.Cell677.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell677.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell678.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell678.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell678.parameters
      (by norm_num [LocalTrialFramesFinal.Cell678.parameters]) (by norm_num [LocalTrialFramesFinal.Cell678.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell678.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell679.exists_closed_trial hpC
        (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell679.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell679.parameters
      (by norm_num [LocalTrialFramesFinal.Cell679.parameters]) (by norm_num [LocalTrialFramesFinal.Cell679.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell679.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose

end HlawkaSchatten.AboveExponent.Checks
