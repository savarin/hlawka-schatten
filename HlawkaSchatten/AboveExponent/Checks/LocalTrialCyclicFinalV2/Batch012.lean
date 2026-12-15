module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell673
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell674
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell675
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell676
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell677
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell678
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell679
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell680
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell681
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell682
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell683
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell684
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell673
open LocalTrialFramesFinal.Cell673
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell673.lower hep hpE) (LocalTrialFramesFinal.Cell673.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell673.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell673.right hep hpE)
end Cell673
namespace Cell674
open LocalTrialFramesFinal.Cell674
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell674.lower hep hpE) (LocalTrialFramesFinal.Cell674.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell674.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell674.right hep hpE)
end Cell674
namespace Cell675
open LocalTrialFramesFinal.Cell675
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell675.lower hep hpE) (LocalTrialFramesFinal.Cell675.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell675.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell675.right hep hpE)
end Cell675
namespace Cell676
open LocalTrialFramesFinal.Cell676
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell676.lower hep hpE) (LocalTrialFramesFinal.Cell676.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell676.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell676.right hep hpE)
end Cell676
namespace Cell677
open LocalTrialFramesFinal.Cell677
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell677.lower hep hpE) (LocalTrialFramesFinal.Cell677.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell677.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell677.right hep hpE)
end Cell677
namespace Cell678
open LocalTrialFramesFinal.Cell678
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell678.lower hep hpE) (LocalTrialFramesFinal.Cell678.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell678.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell678.right hep hpE)
end Cell678
namespace Cell679
open LocalTrialFramesFinal.Cell679
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell679.lower hep hpE) (LocalTrialFramesFinal.Cell679.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell679.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell679.right hep hpE)
end Cell679
namespace Cell680
open LocalTrialFramesFinal.Cell680
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell680.lower hep hpE) (LocalTrialFramesFinal.Cell680.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell680.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell680.right hep hpE)
end Cell680
namespace Cell681
open LocalTrialFramesFinal.Cell681
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell681.lower hep hpE) (LocalTrialFramesFinal.Cell681.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell681.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell681.right hep hpE)
end Cell681
namespace Cell682
open LocalTrialFramesFinal.Cell682
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell682.lower hep hpE) (LocalTrialFramesFinal.Cell682.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell682.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell682.right hep hpE)
end Cell682
namespace Cell683
open LocalTrialFramesFinal.Cell683
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell683.lower hep hpE) (LocalTrialFramesFinal.Cell683.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell683.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell683.right hep hpE)
end Cell683
namespace Cell684
open LocalTrialFramesFinal.Cell684
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell684.lower hep hpE) (LocalTrialFramesFinal.Cell684.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell684.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell684.right hep hpE)
end Cell684
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
