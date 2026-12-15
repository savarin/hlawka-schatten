module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialParameterFrame
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinalV2.Batch025
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell829V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell830V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell831V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell832V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell833V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell834V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell835V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell836V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell837V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell838V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell839V2FinalV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell840V2FinalV3
/-! Same actual stationarytrial, cost/slope, and exact literal endpoint input frame. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph LocalTrialTemplate Set
namespace Cell829
open LocalTrialFramesFinal.Cell829
theorem frame_parameters_checked : EndpointFinal.Cell829V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell829V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell829.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell829
namespace Cell830
open LocalTrialFramesFinal.Cell830
theorem frame_parameters_checked : EndpointFinal.Cell830V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell830V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell830.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell830
namespace Cell831
open LocalTrialFramesFinal.Cell831
theorem frame_parameters_checked : EndpointFinal.Cell831V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell831V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell831.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell831
namespace Cell832
open LocalTrialFramesFinal.Cell832
theorem frame_parameters_checked : EndpointFinal.Cell832V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell832V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell832.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell832
namespace Cell833
open LocalTrialFramesFinal.Cell833
theorem frame_parameters_checked : EndpointFinal.Cell833V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell833V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell833.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell833
namespace Cell834
open LocalTrialFramesFinal.Cell834
theorem frame_parameters_checked : EndpointFinal.Cell834V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell834V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell834.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell834
namespace Cell835
open LocalTrialFramesFinal.Cell835
theorem frame_parameters_checked : EndpointFinal.Cell835V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell835V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell835.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell835
namespace Cell836
open LocalTrialFramesFinal.Cell836
theorem frame_parameters_checked : EndpointFinal.Cell836V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell836V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell836.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell836
namespace Cell837
open LocalTrialFramesFinal.Cell837
theorem frame_parameters_checked : EndpointFinal.Cell837V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell837V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell837.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell837
namespace Cell838
open LocalTrialFramesFinal.Cell838
theorem frame_parameters_checked : EndpointFinal.Cell838V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell838V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell838.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell838
namespace Cell839
open LocalTrialFramesFinal.Cell839
theorem frame_parameters_checked : EndpointFinal.Cell839V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell839V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell839.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell839
namespace Cell840
open LocalTrialFramesFinal.Cell840
theorem frame_parameters_checked : EndpointFinal.Cell840V2.inputs.toList = parameterFrame parameters := by
  decide +kernel
theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell840V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell840.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end Cell840
end HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal
