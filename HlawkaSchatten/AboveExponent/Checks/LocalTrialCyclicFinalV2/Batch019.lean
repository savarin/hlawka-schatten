module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell757
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell758
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell759
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell760
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell761
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell762
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell763
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell764
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell765
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell766
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell767
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell768
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell757
open LocalTrialFramesFinal.Cell757
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell757.lower hep hpE) (LocalTrialFramesFinal.Cell757.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell757.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell757.right hep hpE)
end Cell757
namespace Cell758
open LocalTrialFramesFinal.Cell758
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell758.lower hep hpE) (LocalTrialFramesFinal.Cell758.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell758.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell758.right hep hpE)
end Cell758
namespace Cell759
open LocalTrialFramesFinal.Cell759
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell759.lower hep hpE) (LocalTrialFramesFinal.Cell759.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell759.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell759.right hep hpE)
end Cell759
namespace Cell760
open LocalTrialFramesFinal.Cell760
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell760.lower hep hpE) (LocalTrialFramesFinal.Cell760.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell760.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell760.right hep hpE)
end Cell760
namespace Cell761
open LocalTrialFramesFinal.Cell761
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell761.lower hep hpE) (LocalTrialFramesFinal.Cell761.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell761.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell761.right hep hpE)
end Cell761
namespace Cell762
open LocalTrialFramesFinal.Cell762
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell762.lower hep hpE) (LocalTrialFramesFinal.Cell762.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell762.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell762.right hep hpE)
end Cell762
namespace Cell763
open LocalTrialFramesFinal.Cell763
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell763.lower hep hpE) (LocalTrialFramesFinal.Cell763.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell763.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell763.right hep hpE)
end Cell763
namespace Cell764
open LocalTrialFramesFinal.Cell764
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell764.lower hep hpE) (LocalTrialFramesFinal.Cell764.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell764.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell764.right hep hpE)
end Cell764
namespace Cell765
open LocalTrialFramesFinal.Cell765
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell765.lower hep hpE) (LocalTrialFramesFinal.Cell765.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell765.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell765.right hep hpE)
end Cell765
namespace Cell766
open LocalTrialFramesFinal.Cell766
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell766.lower hep hpE) (LocalTrialFramesFinal.Cell766.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell766.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell766.right hep hpE)
end Cell766
namespace Cell767
open LocalTrialFramesFinal.Cell767
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell767.lower hep hpE) (LocalTrialFramesFinal.Cell767.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell767.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell767.right hep hpE)
end Cell767
namespace Cell768
open LocalTrialFramesFinal.Cell768
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell768.lower hep hpE) (LocalTrialFramesFinal.Cell768.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell768.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell768.right hep hpE)
end Cell768
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
