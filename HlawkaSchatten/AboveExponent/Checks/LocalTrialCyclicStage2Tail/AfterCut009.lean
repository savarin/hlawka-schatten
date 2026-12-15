module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell640
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell641
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell642
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell643
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell644
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell645
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell646
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell647
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell648
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell640
open LocalTrialFramesFinal.Cell640
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell640.lower hep hpE) (LocalTrialFramesFinal.Cell640.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell640.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell640.right hep hpE)
end Cell640
namespace Cell641
open LocalTrialFramesFinal.Cell641
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell641.lower hep hpE) (LocalTrialFramesFinal.Cell641.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell641.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell641.right hep hpE)
end Cell641
namespace Cell642
open LocalTrialFramesFinal.Cell642
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell642.lower hep hpE) (LocalTrialFramesFinal.Cell642.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell642.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell642.right hep hpE)
end Cell642
namespace Cell643
open LocalTrialFramesFinal.Cell643
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell643.lower hep hpE) (LocalTrialFramesFinal.Cell643.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell643.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell643.right hep hpE)
end Cell643
namespace Cell644
open LocalTrialFramesFinal.Cell644
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell644.lower hep hpE) (LocalTrialFramesFinal.Cell644.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell644.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell644.right hep hpE)
end Cell644
namespace Cell645
open LocalTrialFramesFinal.Cell645
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell645.lower hep hpE) (LocalTrialFramesFinal.Cell645.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell645.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell645.right hep hpE)
end Cell645
namespace Cell646
open LocalTrialFramesFinal.Cell646
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell646.lower hep hpE) (LocalTrialFramesFinal.Cell646.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell646.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell646.right hep hpE)
end Cell646
namespace Cell647
open LocalTrialFramesFinal.Cell647
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell647.lower hep hpE) (LocalTrialFramesFinal.Cell647.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell647.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell647.right hep hpE)
end Cell647
namespace Cell648
open LocalTrialFramesFinal.Cell648
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell648.lower hep hpE) (LocalTrialFramesFinal.Cell648.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell648.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell648.right hep hpE)
end Cell648
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
