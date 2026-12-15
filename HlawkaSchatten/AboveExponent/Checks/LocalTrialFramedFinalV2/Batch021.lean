module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialParameterFrame
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinalV2.Batch021
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell781V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell782V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell783V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell784V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell785V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell786V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell787V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell788V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell789V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell790V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell791V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell792V2FinalV3
/-! Same actual stationarytrial, cost/slope, and exact literal endpoint input frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph LocalTrialTemplate Set
namespace Cell781
open LocalTrialFramesFinal.Cell781
theorem frame_parameters_checked : EndpointFinal.Cell781V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell781V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell781.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell781
namespace Cell782
open LocalTrialFramesFinal.Cell782
theorem frame_parameters_checked : EndpointFinal.Cell782V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell782V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell782.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell782
namespace Cell783
open LocalTrialFramesFinal.Cell783
theorem frame_parameters_checked : EndpointFinal.Cell783V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell783V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell783.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell783
namespace Cell784
open LocalTrialFramesFinal.Cell784
theorem frame_parameters_checked : EndpointFinal.Cell784V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell784V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell784.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell784
namespace Cell785
open LocalTrialFramesFinal.Cell785
theorem frame_parameters_checked : EndpointFinal.Cell785V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell785V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell785.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell785
namespace Cell786
open LocalTrialFramesFinal.Cell786
theorem frame_parameters_checked : EndpointFinal.Cell786V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell786V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell786.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell786
namespace Cell787
open LocalTrialFramesFinal.Cell787
theorem frame_parameters_checked : EndpointFinal.Cell787V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell787V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell787.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell787
namespace Cell788
open LocalTrialFramesFinal.Cell788
theorem frame_parameters_checked : EndpointFinal.Cell788V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell788V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell788.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell788
namespace Cell789
open LocalTrialFramesFinal.Cell789
theorem frame_parameters_checked : EndpointFinal.Cell789V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell789V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell789.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell789
namespace Cell790
open LocalTrialFramesFinal.Cell790
theorem frame_parameters_checked : EndpointFinal.Cell790V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell790V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell790.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell790
namespace Cell791
open LocalTrialFramesFinal.Cell791
theorem frame_parameters_checked : EndpointFinal.Cell791V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell791V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell791.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell791
namespace Cell792
open LocalTrialFramesFinal.Cell792
theorem frame_parameters_checked : EndpointFinal.Cell792V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell792V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell792.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell792
end HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
