module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell613
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell614
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell615
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell616
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell617
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell618
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell619
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell620
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell621
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell622
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell623
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell624
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell613
open LocalTrialFramesFinal.Cell613
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell613.lower hep hpE) (LocalTrialFramesFinal.Cell613.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell613.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell613.right hep hpE)
end Cell613
namespace Cell614
open LocalTrialFramesFinal.Cell614
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell614.lower hep hpE) (LocalTrialFramesFinal.Cell614.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell614.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell614.right hep hpE)
end Cell614
namespace Cell615
open LocalTrialFramesFinal.Cell615
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell615.lower hep hpE) (LocalTrialFramesFinal.Cell615.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell615.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell615.right hep hpE)
end Cell615
namespace Cell616
open LocalTrialFramesFinal.Cell616
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell616.lower hep hpE) (LocalTrialFramesFinal.Cell616.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell616.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell616.right hep hpE)
end Cell616
namespace Cell617
open LocalTrialFramesFinal.Cell617
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell617.lower hep hpE) (LocalTrialFramesFinal.Cell617.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell617.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell617.right hep hpE)
end Cell617
namespace Cell618
open LocalTrialFramesFinal.Cell618
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell618.lower hep hpE) (LocalTrialFramesFinal.Cell618.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell618.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell618.right hep hpE)
end Cell618
namespace Cell619
open LocalTrialFramesFinal.Cell619
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell619.lower hep hpE) (LocalTrialFramesFinal.Cell619.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell619.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell619.right hep hpE)
end Cell619
namespace Cell620
open LocalTrialFramesFinal.Cell620
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell620.lower hep hpE) (LocalTrialFramesFinal.Cell620.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell620.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell620.right hep hpE)
end Cell620
namespace Cell621
open LocalTrialFramesFinal.Cell621
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell621.lower hep hpE) (LocalTrialFramesFinal.Cell621.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell621.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell621.right hep hpE)
end Cell621
namespace Cell622
open LocalTrialFramesFinal.Cell622
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell622.lower hep hpE) (LocalTrialFramesFinal.Cell622.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell622.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell622.right hep hpE)
end Cell622
namespace Cell623
open LocalTrialFramesFinal.Cell623
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell623.lower hep hpE) (LocalTrialFramesFinal.Cell623.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell623.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell623.right hep hpE)
end Cell623
namespace Cell624
open LocalTrialFramesFinal.Cell624
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell624.lower hep hpE) (LocalTrialFramesFinal.Cell624.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell624.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell624.right hep hpE)
end Cell624
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
