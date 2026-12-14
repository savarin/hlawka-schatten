/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ClosedTrialFrameDomain
public import HlawkaSchatten.AboveExponent.Checks.ExponentGrid
public import HlawkaSchatten.AboveExponent.Foundation.FirstGridCut
public import HlawkaSchatten.AboveExponent.Comparison.GlobalClose
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell541V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell542V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell543V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell544V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell545V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell546V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell547V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell548V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell549V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell550V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell551V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell552V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell553V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell554V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell555V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell556V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell557V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell558V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell559V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell560V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell561V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell562V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell563V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell564V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell565V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell566V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell567V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell568V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell569V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell570V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell571V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell572V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell573V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell574V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell575V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell576V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell577V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell578V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell579V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell580V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell581V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell582V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell583V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell584V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell585V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell586V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell587V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell588V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell589V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell590V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell591V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell592V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell593V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell594V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell595V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell596V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell597V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell598V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell599V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell600V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell601V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell602V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell603V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell604V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell605V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell606V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell607V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell608V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell609V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell610V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell611V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell612V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell613V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell614V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell615V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell616V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell617V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell618V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell619V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell620V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell621V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell622V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell623V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell624V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell625V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell626V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell627V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell628V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell629V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell630V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell631V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell632V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell633V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell634V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell635V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell636V4
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell637V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell638V5
public import HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell639V5

/-! # The original 99 closed endpoint cells cover the first closed target cut -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem first_cut_reciprocal_lower_of_physical_bounds {p : ℝ} (hpC : criticalExponent < p)
    (hpTop : p ≤ (16/5 : ℝ)) (X : SharpTriple p)
    (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    1/cyclicConstant p ≤ sharpReciprocal p := by
  have hp0 : (541/200 : ℝ) ≤ p := first_grid_cut_lt_criticalExponent.le.trans hpC.le
  have hp1 : p ≤ (640 : ℝ)/200 := by simpa only [show (640 : ℝ)/200 = 16/5 by norm_num] using hpTop
  obtain ⟨j,hj,hlo,hhi⟩ := closed_scaled_grid_cover (a:=541) (b:=640) (d:=200)
    (by decide) (by decide) hp0 hp1
  rcases Finset.mem_Ico.mp hj with ⟨hj0,hj1⟩
  have hp2 : 2 < p := lt_trans two_lt_criticalExponent hpC
  interval_cases j
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell541.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell541.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell541.parameters
      (by norm_num [LocalTrialFramesFinal.Cell541.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell541.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell541.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell542.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell542.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell542.parameters
      (by norm_num [LocalTrialFramesFinal.Cell542.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell542.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell542.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell543.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell543.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell543.parameters
      (by norm_num [LocalTrialFramesFinal.Cell543.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell543.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell543.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell544.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell544.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell544.parameters
      (by norm_num [LocalTrialFramesFinal.Cell544.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell544.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell544.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell545.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell545.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell545.parameters
      (by norm_num [LocalTrialFramesFinal.Cell545.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell545.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell545.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell546.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell546.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell546.parameters
      (by norm_num [LocalTrialFramesFinal.Cell546.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell546.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell546.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell547.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell547.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell547.parameters
      (by norm_num [LocalTrialFramesFinal.Cell547.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell547.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell547.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell548.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell548.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell548.parameters
      (by norm_num [LocalTrialFramesFinal.Cell548.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell548.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell548.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell549.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell549.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell549.parameters
      (by norm_num [LocalTrialFramesFinal.Cell549.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell549.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell549.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell550.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell550.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell550.parameters
      (by norm_num [LocalTrialFramesFinal.Cell550.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell550.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell550.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell551.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell551.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell551.parameters
      (by norm_num [LocalTrialFramesFinal.Cell551.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell551.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell551.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell552.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell552.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell552.parameters
      (by norm_num [LocalTrialFramesFinal.Cell552.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell552.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell552.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell553.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell553.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell553.parameters
      (by norm_num [LocalTrialFramesFinal.Cell553.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell553.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell553.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell554.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell554.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell554.parameters
      (by norm_num [LocalTrialFramesFinal.Cell554.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell554.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell554.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell555.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell555.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell555.parameters
      (by norm_num [LocalTrialFramesFinal.Cell555.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell555.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell555.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell556.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell556.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell556.parameters
      (by norm_num [LocalTrialFramesFinal.Cell556.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell556.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell556.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell557.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell557.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell557.parameters
      (by norm_num [LocalTrialFramesFinal.Cell557.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell557.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell557.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell558.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell558.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell558.parameters
      (by norm_num [LocalTrialFramesFinal.Cell558.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell558.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell558.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell559.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell559.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell559.parameters
      (by norm_num [LocalTrialFramesFinal.Cell559.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell559.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell559.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell560.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell560.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell560.parameters
      (by norm_num [LocalTrialFramesFinal.Cell560.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell560.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell560.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell561.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell561.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell561.parameters
      (by norm_num [LocalTrialFramesFinal.Cell561.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell561.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell561.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell562.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell562.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell562.parameters
      (by norm_num [LocalTrialFramesFinal.Cell562.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell562.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell562.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell563.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell563.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell563.parameters
      (by norm_num [LocalTrialFramesFinal.Cell563.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell563.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell563.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell564.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell564.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell564.parameters
      (by norm_num [LocalTrialFramesFinal.Cell564.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell564.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell564.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell565.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell565.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell565.parameters
      (by norm_num [LocalTrialFramesFinal.Cell565.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell565.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell565.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell566.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell566.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell566.parameters
      (by norm_num [LocalTrialFramesFinal.Cell566.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell566.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell566.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell567.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell567.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell567.parameters
      (by norm_num [LocalTrialFramesFinal.Cell567.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell567.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell567.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell568.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell568.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell568.parameters
      (by norm_num [LocalTrialFramesFinal.Cell568.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell568.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell568.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell569.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell569.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell569.parameters
      (by norm_num [LocalTrialFramesFinal.Cell569.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell569.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell569.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell570.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell570.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell570.parameters
      (by norm_num [LocalTrialFramesFinal.Cell570.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell570.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell570.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell571.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell571.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell571.parameters
      (by norm_num [LocalTrialFramesFinal.Cell571.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell571.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell571.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell572.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell572.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell572.parameters
      (by norm_num [LocalTrialFramesFinal.Cell572.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell572.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell572.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell573.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell573.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell573.parameters
      (by norm_num [LocalTrialFramesFinal.Cell573.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell573.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell573.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell574.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell574.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell574.parameters
      (by norm_num [LocalTrialFramesFinal.Cell574.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell574.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell574.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell575.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell575.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell575.parameters
      (by norm_num [LocalTrialFramesFinal.Cell575.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell575.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell575.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell576.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell576.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell576.parameters
      (by norm_num [LocalTrialFramesFinal.Cell576.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell576.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell576.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell577.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell577.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell577.parameters
      (by norm_num [LocalTrialFramesFinal.Cell577.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell577.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell577.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell578.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell578.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell578.parameters
      (by norm_num [LocalTrialFramesFinal.Cell578.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell578.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell578.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell579.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell579.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell579.parameters
      (by norm_num [LocalTrialFramesFinal.Cell579.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell579.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell579.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell580.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell580.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell580.parameters
      (by norm_num [LocalTrialFramesFinal.Cell580.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell580.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell580.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell581.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell581.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell581.parameters
      (by norm_num [LocalTrialFramesFinal.Cell581.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell581.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell581.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell582.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell582.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell582.parameters
      (by norm_num [LocalTrialFramesFinal.Cell582.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell582.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell582.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell583.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell583.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell583.parameters
      (by norm_num [LocalTrialFramesFinal.Cell583.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell583.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell583.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell584.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell584.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell584.parameters
      (by norm_num [LocalTrialFramesFinal.Cell584.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell584.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell584.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell585.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell585.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell585.parameters
      (by norm_num [LocalTrialFramesFinal.Cell585.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell585.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell585.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell586.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell586.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell586.parameters
      (by norm_num [LocalTrialFramesFinal.Cell586.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell586.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell586.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell587.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell587.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell587.parameters
      (by norm_num [LocalTrialFramesFinal.Cell587.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell587.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell587.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell588.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell588.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell588.parameters
      (by norm_num [LocalTrialFramesFinal.Cell588.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell588.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell588.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell589.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell589.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell589.parameters
      (by norm_num [LocalTrialFramesFinal.Cell589.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell589.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell589.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell590.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell590.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell590.parameters
      (by norm_num [LocalTrialFramesFinal.Cell590.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell590.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell590.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell591.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell591.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell591.parameters
      (by norm_num [LocalTrialFramesFinal.Cell591.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell591.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell591.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell592.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell592.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell592.parameters
      (by norm_num [LocalTrialFramesFinal.Cell592.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell592.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell592.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell593.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell593.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell593.parameters
      (by norm_num [LocalTrialFramesFinal.Cell593.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell593.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell593.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell594.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell594.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell594.parameters
      (by norm_num [LocalTrialFramesFinal.Cell594.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell594.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell594.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell595.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell595.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell595.parameters
      (by norm_num [LocalTrialFramesFinal.Cell595.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell595.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell595.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell596.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell596.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell596.parameters
      (by norm_num [LocalTrialFramesFinal.Cell596.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell596.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell596.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell597.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell597.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell597.parameters
      (by norm_num [LocalTrialFramesFinal.Cell597.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell597.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell597.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell598.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell598.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell598.parameters
      (by norm_num [LocalTrialFramesFinal.Cell598.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell598.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell598.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell599.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell599.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell599.parameters
      (by norm_num [LocalTrialFramesFinal.Cell599.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell599.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell599.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell600.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell600.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell600.parameters
      (by norm_num [LocalTrialFramesFinal.Cell600.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell600.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell600.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell601.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell601.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell601.parameters
      (by norm_num [LocalTrialFramesFinal.Cell601.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell601.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell601.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell602.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell602.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell602.parameters
      (by norm_num [LocalTrialFramesFinal.Cell602.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell602.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell602.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell603.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell603.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell603.parameters
      (by norm_num [LocalTrialFramesFinal.Cell603.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell603.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell603.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell604.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell604.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell604.parameters
      (by norm_num [LocalTrialFramesFinal.Cell604.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell604.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell604.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell605.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell605.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell605.parameters
      (by norm_num [LocalTrialFramesFinal.Cell605.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell605.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell605.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell606.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell606.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell606.parameters
      (by norm_num [LocalTrialFramesFinal.Cell606.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell606.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell606.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell607.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell607.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell607.parameters
      (by norm_num [LocalTrialFramesFinal.Cell607.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell607.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell607.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell608.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell608.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell608.parameters
      (by norm_num [LocalTrialFramesFinal.Cell608.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell608.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell608.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell609.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell609.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell609.parameters
      (by norm_num [LocalTrialFramesFinal.Cell609.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell609.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell609.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell610.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell610.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell610.parameters
      (by norm_num [LocalTrialFramesFinal.Cell610.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell610.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell610.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell611.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell611.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell611.parameters
      (by norm_num [LocalTrialFramesFinal.Cell611.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell611.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell611.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell612.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell612.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell612.parameters
      (by norm_num [LocalTrialFramesFinal.Cell612.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell612.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell612.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell613.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell613.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell613.parameters
      (by norm_num [LocalTrialFramesFinal.Cell613.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell613.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell613.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell614.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell614.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell614.parameters
      (by norm_num [LocalTrialFramesFinal.Cell614.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell614.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell614.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell615.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell615.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell615.parameters
      (by norm_num [LocalTrialFramesFinal.Cell615.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell615.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell615.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell616.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell616.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell616.parameters
      (by norm_num [LocalTrialFramesFinal.Cell616.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell616.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell616.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell617.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell617.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell617.parameters
      (by norm_num [LocalTrialFramesFinal.Cell617.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell617.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell617.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell618.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell618.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell618.parameters
      (by norm_num [LocalTrialFramesFinal.Cell618.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell618.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell618.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell619.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell619.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell619.parameters
      (by norm_num [LocalTrialFramesFinal.Cell619.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell619.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell619.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell620.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell620.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell620.parameters
      (by norm_num [LocalTrialFramesFinal.Cell620.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell620.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell620.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell621.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell621.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell621.parameters
      (by norm_num [LocalTrialFramesFinal.Cell621.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell621.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell621.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell622.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell622.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell622.parameters
      (by norm_num [LocalTrialFramesFinal.Cell622.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell622.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell622.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell623.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell623.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell623.parameters
      (by norm_num [LocalTrialFramesFinal.Cell623.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell623.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell623.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell624.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell624.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell624.parameters
      (by norm_num [LocalTrialFramesFinal.Cell624.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell624.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell624.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell625.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell625.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell625.parameters
      (by norm_num [LocalTrialFramesFinal.Cell625.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell625.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell625.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell626.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell626.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell626.parameters
      (by norm_num [LocalTrialFramesFinal.Cell626.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell626.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell626.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell627.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell627.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell627.parameters
      (by norm_num [LocalTrialFramesFinal.Cell627.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell627.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell627.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell628.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell628.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell628.parameters
      (by norm_num [LocalTrialFramesFinal.Cell628.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell628.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell628.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell629.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell629.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell629.parameters
      (by norm_num [LocalTrialFramesFinal.Cell629.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell629.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell629.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell630.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell630.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell630.parameters
      (by norm_num [LocalTrialFramesFinal.Cell630.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell630.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell630.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell631.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell631.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell631.parameters
      (by norm_num [LocalTrialFramesFinal.Cell631.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell631.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell631.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell632.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell632.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell632.parameters
      (by norm_num [LocalTrialFramesFinal.Cell632.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell632.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell632.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell633.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell633.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell633.parameters
      (by norm_num [LocalTrialFramesFinal.Cell633.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell633.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell633.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell634.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell634.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell634.parameters
      (by norm_num [LocalTrialFramesFinal.Cell634.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell634.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell634.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell635.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell635.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell635.parameters
      (by norm_num [LocalTrialFramesFinal.Cell635.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell635.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell635.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell636.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell636.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell636.parameters
      (by norm_num [LocalTrialFramesFinal.Cell636.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell636.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell636.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell637.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell637.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell637.parameters
      (by norm_num [LocalTrialFramesFinal.Cell637.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell637.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell637.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell638.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell638.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell638.parameters
      (by norm_num [LocalTrialFramesFinal.Cell638.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell638.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell638.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose
  · obtain ⟨tau,mu,hframe,hcost,_hslope,hclose⟩ :=
      ClosedEndpointFinal.Cell639.exists_closed_trial hpC (by convert hlo using 1 <;> norm_num) (by convert hhi using 1 <;> norm_num)
        X hN hdiag hother hW hhead hTV
    rw [LocalTrialFramedFinal.Cell639.frame_parameters_checked] at hframe
    have hd := LocalTrialTemplate.parameterFrame_cyclic_domain LocalTrialFramesFinal.Cell639.parameters
      (by norm_num [LocalTrialFramesFinal.Cell639.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell639.parameters])
      (by norm_num [LocalTrialFramesFinal.Cell639.parameters]) hframe
    exact (inv_cyclicConstant_le_of_cost_zero hp2 hd.2 hd.1 hcost).trans hclose

end HlawkaSchatten.AboveExponent.Checks
