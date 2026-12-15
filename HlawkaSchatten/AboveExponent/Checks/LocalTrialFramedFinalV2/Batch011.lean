module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialParameterFrame
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinalV2.Batch011
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell661V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell662V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell663V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell664V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell665V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell666V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell667V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell668V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell669V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell670V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell671V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell672V2FinalV3
/-! Same actual stationarytrial, cost/slope, and exact literal endpoint input frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph LocalTrialTemplate Set
namespace Cell661
open LocalTrialFramesFinal.Cell661
theorem frame_parameters_checked : EndpointFinal.Cell661V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell661V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell661.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell661
namespace Cell662
open LocalTrialFramesFinal.Cell662
theorem frame_parameters_checked : EndpointFinal.Cell662V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell662V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell662.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell662
namespace Cell663
open LocalTrialFramesFinal.Cell663
theorem frame_parameters_checked : EndpointFinal.Cell663V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell663V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell663.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell663
namespace Cell664
open LocalTrialFramesFinal.Cell664
theorem frame_parameters_checked : EndpointFinal.Cell664V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell664V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell664.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell664
namespace Cell665
open LocalTrialFramesFinal.Cell665
theorem frame_parameters_checked : EndpointFinal.Cell665V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell665V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell665.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell665
namespace Cell666
open LocalTrialFramesFinal.Cell666
theorem frame_parameters_checked : EndpointFinal.Cell666V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell666V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell666.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell666
namespace Cell667
open LocalTrialFramesFinal.Cell667
theorem frame_parameters_checked : EndpointFinal.Cell667V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell667V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell667.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell667
namespace Cell668
open LocalTrialFramesFinal.Cell668
theorem frame_parameters_checked : EndpointFinal.Cell668V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell668V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell668.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell668
namespace Cell669
open LocalTrialFramesFinal.Cell669
theorem frame_parameters_checked : EndpointFinal.Cell669V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell669V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell669.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell669
namespace Cell670
open LocalTrialFramesFinal.Cell670
theorem frame_parameters_checked : EndpointFinal.Cell670V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell670V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell670.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell670
namespace Cell671
open LocalTrialFramesFinal.Cell671
theorem frame_parameters_checked : EndpointFinal.Cell671V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell671V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell671.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell671
namespace Cell672
open LocalTrialFramesFinal.Cell672
theorem frame_parameters_checked : EndpointFinal.Cell672V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell672V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell672.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell672
end HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
