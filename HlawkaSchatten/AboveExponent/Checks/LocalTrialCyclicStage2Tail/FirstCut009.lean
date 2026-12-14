module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell637
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell638
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell639
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell637
open LocalTrialFramesFinal.Cell637
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell637.lower hep hpE) (LocalTrialFramesFinal.Cell637.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell637.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell637.right hep hpE)
end Cell637
namespace Cell638
open LocalTrialFramesFinal.Cell638
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell638.lower hep hpE) (LocalTrialFramesFinal.Cell638.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell638.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell638.right hep hpE)
end Cell638
namespace Cell639
open LocalTrialFramesFinal.Cell639
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell639.lower hep hpE) (LocalTrialFramesFinal.Cell639.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell639.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell639.right hep hpE)
end Cell639
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
