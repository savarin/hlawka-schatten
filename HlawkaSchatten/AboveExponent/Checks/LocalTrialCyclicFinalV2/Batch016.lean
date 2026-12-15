module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell721
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell722
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell723
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell724
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell725
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell726
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell727
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell728
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell729
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell730
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell731
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell732
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell721
open LocalTrialFramesFinal.Cell721
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell721.lower hep hpE) (LocalTrialFramesFinal.Cell721.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell721.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell721.right hep hpE)
end Cell721
namespace Cell722
open LocalTrialFramesFinal.Cell722
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell722.lower hep hpE) (LocalTrialFramesFinal.Cell722.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell722.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell722.right hep hpE)
end Cell722
namespace Cell723
open LocalTrialFramesFinal.Cell723
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell723.lower hep hpE) (LocalTrialFramesFinal.Cell723.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell723.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell723.right hep hpE)
end Cell723
namespace Cell724
open LocalTrialFramesFinal.Cell724
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell724.lower hep hpE) (LocalTrialFramesFinal.Cell724.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell724.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell724.right hep hpE)
end Cell724
namespace Cell725
open LocalTrialFramesFinal.Cell725
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell725.lower hep hpE) (LocalTrialFramesFinal.Cell725.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell725.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell725.right hep hpE)
end Cell725
namespace Cell726
open LocalTrialFramesFinal.Cell726
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell726.lower hep hpE) (LocalTrialFramesFinal.Cell726.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell726.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell726.right hep hpE)
end Cell726
namespace Cell727
open LocalTrialFramesFinal.Cell727
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell727.lower hep hpE) (LocalTrialFramesFinal.Cell727.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell727.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell727.right hep hpE)
end Cell727
namespace Cell728
open LocalTrialFramesFinal.Cell728
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell728.lower hep hpE) (LocalTrialFramesFinal.Cell728.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell728.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell728.right hep hpE)
end Cell728
namespace Cell729
open LocalTrialFramesFinal.Cell729
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell729.lower hep hpE) (LocalTrialFramesFinal.Cell729.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell729.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell729.right hep hpE)
end Cell729
namespace Cell730
open LocalTrialFramesFinal.Cell730
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell730.lower hep hpE) (LocalTrialFramesFinal.Cell730.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell730.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell730.right hep hpE)
end Cell730
namespace Cell731
open LocalTrialFramesFinal.Cell731
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell731.lower hep hpE) (LocalTrialFramesFinal.Cell731.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell731.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell731.right hep hpE)
end Cell731
namespace Cell732
open LocalTrialFramesFinal.Cell732
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell732.lower hep hpE) (LocalTrialFramesFinal.Cell732.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell732.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell732.right hep hpE)
end Cell732
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
