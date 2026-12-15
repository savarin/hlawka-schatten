module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialParameterFrame
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinalV2.Batch026
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell841V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell842V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell843V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell844V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell845V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell846V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell847V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell848V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell849V2FinalV3
/-! Same actual stationarytrial, cost/slope, and exact literal endpoint input frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph LocalTrialTemplate Set
namespace Cell841
open LocalTrialFramesFinal.Cell841
theorem frame_parameters_checked : EndpointFinal.Cell841V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell841V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell841.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell841
namespace Cell842
open LocalTrialFramesFinal.Cell842
theorem frame_parameters_checked : EndpointFinal.Cell842V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell842V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell842.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell842
namespace Cell843
open LocalTrialFramesFinal.Cell843
theorem frame_parameters_checked : EndpointFinal.Cell843V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell843V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell843.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell843
namespace Cell844
open LocalTrialFramesFinal.Cell844
theorem frame_parameters_checked : EndpointFinal.Cell844V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell844V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell844.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell844
namespace Cell845
open LocalTrialFramesFinal.Cell845
theorem frame_parameters_checked : EndpointFinal.Cell845V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell845V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell845.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell845
namespace Cell846
open LocalTrialFramesFinal.Cell846
theorem frame_parameters_checked : EndpointFinal.Cell846V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell846V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell846.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell846
namespace Cell847
open LocalTrialFramesFinal.Cell847
theorem frame_parameters_checked : EndpointFinal.Cell847V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell847V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell847.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell847
namespace Cell848
open LocalTrialFramesFinal.Cell848
theorem frame_parameters_checked : EndpointFinal.Cell848V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell848V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell848.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell848
namespace Cell849
open LocalTrialFramesFinal.Cell849
theorem frame_parameters_checked : EndpointFinal.Cell849V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell849V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell849.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell849
end HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
