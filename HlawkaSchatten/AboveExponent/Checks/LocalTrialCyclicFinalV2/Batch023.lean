module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell805
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell806
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell807
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell808
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell809
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell810
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell811
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell812
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell813
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell814
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell815
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell816
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell805
open LocalTrialFramesFinal.Cell805
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell805.lower hep hpE) (LocalTrialFramesFinal.Cell805.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell805.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell805.right hep hpE)
end Cell805
namespace Cell806
open LocalTrialFramesFinal.Cell806
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell806.lower hep hpE) (LocalTrialFramesFinal.Cell806.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell806.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell806.right hep hpE)
end Cell806
namespace Cell807
open LocalTrialFramesFinal.Cell807
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell807.lower hep hpE) (LocalTrialFramesFinal.Cell807.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell807.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell807.right hep hpE)
end Cell807
namespace Cell808
open LocalTrialFramesFinal.Cell808
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell808.lower hep hpE) (LocalTrialFramesFinal.Cell808.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell808.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell808.right hep hpE)
end Cell808
namespace Cell809
open LocalTrialFramesFinal.Cell809
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell809.lower hep hpE) (LocalTrialFramesFinal.Cell809.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell809.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell809.right hep hpE)
end Cell809
namespace Cell810
open LocalTrialFramesFinal.Cell810
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell810.lower hep hpE) (LocalTrialFramesFinal.Cell810.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell810.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell810.right hep hpE)
end Cell810
namespace Cell811
open LocalTrialFramesFinal.Cell811
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell811.lower hep hpE) (LocalTrialFramesFinal.Cell811.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell811.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell811.right hep hpE)
end Cell811
namespace Cell812
open LocalTrialFramesFinal.Cell812
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell812.lower hep hpE) (LocalTrialFramesFinal.Cell812.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell812.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell812.right hep hpE)
end Cell812
namespace Cell813
open LocalTrialFramesFinal.Cell813
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell813.lower hep hpE) (LocalTrialFramesFinal.Cell813.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell813.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell813.right hep hpE)
end Cell813
namespace Cell814
open LocalTrialFramesFinal.Cell814
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell814.lower hep hpE) (LocalTrialFramesFinal.Cell814.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell814.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell814.right hep hpE)
end Cell814
namespace Cell815
open LocalTrialFramesFinal.Cell815
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell815.lower hep hpE) (LocalTrialFramesFinal.Cell815.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell815.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell815.right hep hpE)
end Cell815
namespace Cell816
open LocalTrialFramesFinal.Cell816
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell816.lower hep hpE) (LocalTrialFramesFinal.Cell816.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell816.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell816.right hep hpE)
end Cell816
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
