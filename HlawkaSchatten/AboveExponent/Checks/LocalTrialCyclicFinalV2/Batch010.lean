module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell649
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell650
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell651
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell652
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell653
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell654
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell655
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell656
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell657
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell658
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell659
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell660
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell649
open LocalTrialFramesFinal.Cell649
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell649.lower hep hpE) (LocalTrialFramesFinal.Cell649.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell649.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell649.right hep hpE)
end Cell649
namespace Cell650
open LocalTrialFramesFinal.Cell650
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell650.lower hep hpE) (LocalTrialFramesFinal.Cell650.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell650.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell650.right hep hpE)
end Cell650
namespace Cell651
open LocalTrialFramesFinal.Cell651
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell651.lower hep hpE) (LocalTrialFramesFinal.Cell651.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell651.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell651.right hep hpE)
end Cell651
namespace Cell652
open LocalTrialFramesFinal.Cell652
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell652.lower hep hpE) (LocalTrialFramesFinal.Cell652.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell652.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell652.right hep hpE)
end Cell652
namespace Cell653
open LocalTrialFramesFinal.Cell653
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell653.lower hep hpE) (LocalTrialFramesFinal.Cell653.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell653.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell653.right hep hpE)
end Cell653
namespace Cell654
open LocalTrialFramesFinal.Cell654
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell654.lower hep hpE) (LocalTrialFramesFinal.Cell654.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell654.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell654.right hep hpE)
end Cell654
namespace Cell655
open LocalTrialFramesFinal.Cell655
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell655.lower hep hpE) (LocalTrialFramesFinal.Cell655.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell655.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell655.right hep hpE)
end Cell655
namespace Cell656
open LocalTrialFramesFinal.Cell656
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell656.lower hep hpE) (LocalTrialFramesFinal.Cell656.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell656.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell656.right hep hpE)
end Cell656
namespace Cell657
open LocalTrialFramesFinal.Cell657
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell657.lower hep hpE) (LocalTrialFramesFinal.Cell657.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell657.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell657.right hep hpE)
end Cell657
namespace Cell658
open LocalTrialFramesFinal.Cell658
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell658.lower hep hpE) (LocalTrialFramesFinal.Cell658.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell658.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell658.right hep hpE)
end Cell658
namespace Cell659
open LocalTrialFramesFinal.Cell659
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell659.lower hep hpE) (LocalTrialFramesFinal.Cell659.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell659.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell659.right hep hpE)
end Cell659
namespace Cell660
open LocalTrialFramesFinal.Cell660
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell660.lower hep hpE) (LocalTrialFramesFinal.Cell660.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell660.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell660.right hep hpE)
end Cell660
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
