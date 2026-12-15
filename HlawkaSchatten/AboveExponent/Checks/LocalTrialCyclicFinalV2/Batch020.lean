module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell769
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell770
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell771
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell772
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell773
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell774
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell775
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell776
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell777
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell778
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell779
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell780
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell769
open LocalTrialFramesFinal.Cell769
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell769.lower hep hpE) (LocalTrialFramesFinal.Cell769.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell769.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell769.right hep hpE)
end Cell769
namespace Cell770
open LocalTrialFramesFinal.Cell770
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell770.lower hep hpE) (LocalTrialFramesFinal.Cell770.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell770.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell770.right hep hpE)
end Cell770
namespace Cell771
open LocalTrialFramesFinal.Cell771
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell771.lower hep hpE) (LocalTrialFramesFinal.Cell771.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell771.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell771.right hep hpE)
end Cell771
namespace Cell772
open LocalTrialFramesFinal.Cell772
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell772.lower hep hpE) (LocalTrialFramesFinal.Cell772.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell772.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell772.right hep hpE)
end Cell772
namespace Cell773
open LocalTrialFramesFinal.Cell773
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell773.lower hep hpE) (LocalTrialFramesFinal.Cell773.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell773.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell773.right hep hpE)
end Cell773
namespace Cell774
open LocalTrialFramesFinal.Cell774
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell774.lower hep hpE) (LocalTrialFramesFinal.Cell774.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell774.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell774.right hep hpE)
end Cell774
namespace Cell775
open LocalTrialFramesFinal.Cell775
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell775.lower hep hpE) (LocalTrialFramesFinal.Cell775.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell775.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell775.right hep hpE)
end Cell775
namespace Cell776
open LocalTrialFramesFinal.Cell776
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell776.lower hep hpE) (LocalTrialFramesFinal.Cell776.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell776.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell776.right hep hpE)
end Cell776
namespace Cell777
open LocalTrialFramesFinal.Cell777
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell777.lower hep hpE) (LocalTrialFramesFinal.Cell777.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell777.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell777.right hep hpE)
end Cell777
namespace Cell778
open LocalTrialFramesFinal.Cell778
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell778.lower hep hpE) (LocalTrialFramesFinal.Cell778.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell778.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell778.right hep hpE)
end Cell778
namespace Cell779
open LocalTrialFramesFinal.Cell779
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell779.lower hep hpE) (LocalTrialFramesFinal.Cell779.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell779.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell779.right hep hpE)
end Cell779
namespace Cell780
open LocalTrialFramesFinal.Cell780
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell780.lower hep hpE) (LocalTrialFramesFinal.Cell780.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell780.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell780.right hep hpE)
end Cell780
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
