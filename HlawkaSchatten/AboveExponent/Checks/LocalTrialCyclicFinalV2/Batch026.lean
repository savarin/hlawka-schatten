module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell841
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell842
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell843
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell844
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell845
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell846
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell847
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell848
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell849
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell841
open LocalTrialFramesFinal.Cell841
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell841.lower hep hpE) (LocalTrialFramesFinal.Cell841.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell841.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell841.right hep hpE)
end Cell841
namespace Cell842
open LocalTrialFramesFinal.Cell842
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell842.lower hep hpE) (LocalTrialFramesFinal.Cell842.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell842.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell842.right hep hpE)
end Cell842
namespace Cell843
open LocalTrialFramesFinal.Cell843
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell843.lower hep hpE) (LocalTrialFramesFinal.Cell843.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell843.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell843.right hep hpE)
end Cell843
namespace Cell844
open LocalTrialFramesFinal.Cell844
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell844.lower hep hpE) (LocalTrialFramesFinal.Cell844.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell844.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell844.right hep hpE)
end Cell844
namespace Cell845
open LocalTrialFramesFinal.Cell845
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell845.lower hep hpE) (LocalTrialFramesFinal.Cell845.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell845.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell845.right hep hpE)
end Cell845
namespace Cell846
open LocalTrialFramesFinal.Cell846
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell846.lower hep hpE) (LocalTrialFramesFinal.Cell846.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell846.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell846.right hep hpE)
end Cell846
namespace Cell847
open LocalTrialFramesFinal.Cell847
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell847.lower hep hpE) (LocalTrialFramesFinal.Cell847.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell847.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell847.right hep hpE)
end Cell847
namespace Cell848
open LocalTrialFramesFinal.Cell848
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell848.lower hep hpE) (LocalTrialFramesFinal.Cell848.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell848.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell848.right hep hpE)
end Cell848
namespace Cell849
open LocalTrialFramesFinal.Cell849
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell849.lower hep hpE) (LocalTrialFramesFinal.Cell849.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell849.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell849.right hep hpE)
end Cell849
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
