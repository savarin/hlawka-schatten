module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell625
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell626
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell627
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell628
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell629
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell630
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell631
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell632
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell633
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell634
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell635
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell636
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell625
open LocalTrialFramesFinal.Cell625
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell625.lower hep hpE) (LocalTrialFramesFinal.Cell625.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell625.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell625.right hep hpE)
end Cell625
namespace Cell626
open LocalTrialFramesFinal.Cell626
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell626.lower hep hpE) (LocalTrialFramesFinal.Cell626.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell626.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell626.right hep hpE)
end Cell626
namespace Cell627
open LocalTrialFramesFinal.Cell627
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell627.lower hep hpE) (LocalTrialFramesFinal.Cell627.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell627.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell627.right hep hpE)
end Cell627
namespace Cell628
open LocalTrialFramesFinal.Cell628
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell628.lower hep hpE) (LocalTrialFramesFinal.Cell628.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell628.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell628.right hep hpE)
end Cell628
namespace Cell629
open LocalTrialFramesFinal.Cell629
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell629.lower hep hpE) (LocalTrialFramesFinal.Cell629.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell629.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell629.right hep hpE)
end Cell629
namespace Cell630
open LocalTrialFramesFinal.Cell630
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell630.lower hep hpE) (LocalTrialFramesFinal.Cell630.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell630.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell630.right hep hpE)
end Cell630
namespace Cell631
open LocalTrialFramesFinal.Cell631
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell631.lower hep hpE) (LocalTrialFramesFinal.Cell631.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell631.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell631.right hep hpE)
end Cell631
namespace Cell632
open LocalTrialFramesFinal.Cell632
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell632.lower hep hpE) (LocalTrialFramesFinal.Cell632.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell632.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell632.right hep hpE)
end Cell632
namespace Cell633
open LocalTrialFramesFinal.Cell633
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell633.lower hep hpE) (LocalTrialFramesFinal.Cell633.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell633.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell633.right hep hpE)
end Cell633
namespace Cell634
open LocalTrialFramesFinal.Cell634
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell634.lower hep hpE) (LocalTrialFramesFinal.Cell634.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell634.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell634.right hep hpE)
end Cell634
namespace Cell635
open LocalTrialFramesFinal.Cell635
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell635.lower hep hpE) (LocalTrialFramesFinal.Cell635.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell635.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell635.right hep hpE)
end Cell635
namespace Cell636
open LocalTrialFramesFinal.Cell636
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell636.lower hep hpE) (LocalTrialFramesFinal.Cell636.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell636.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell636.right hep hpE)
end Cell636
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
