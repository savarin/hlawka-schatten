module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell829
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell830
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell831
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell832
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell833
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell834
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell835
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell836
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell837
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell838
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell839
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell840
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell829
open LocalTrialFramesFinal.Cell829
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell829.lower hep hpE) (LocalTrialFramesFinal.Cell829.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell829.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell829.right hep hpE)
end Cell829
namespace Cell830
open LocalTrialFramesFinal.Cell830
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell830.lower hep hpE) (LocalTrialFramesFinal.Cell830.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell830.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell830.right hep hpE)
end Cell830
namespace Cell831
open LocalTrialFramesFinal.Cell831
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell831.lower hep hpE) (LocalTrialFramesFinal.Cell831.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell831.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell831.right hep hpE)
end Cell831
namespace Cell832
open LocalTrialFramesFinal.Cell832
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell832.lower hep hpE) (LocalTrialFramesFinal.Cell832.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell832.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell832.right hep hpE)
end Cell832
namespace Cell833
open LocalTrialFramesFinal.Cell833
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell833.lower hep hpE) (LocalTrialFramesFinal.Cell833.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell833.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell833.right hep hpE)
end Cell833
namespace Cell834
open LocalTrialFramesFinal.Cell834
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell834.lower hep hpE) (LocalTrialFramesFinal.Cell834.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell834.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell834.right hep hpE)
end Cell834
namespace Cell835
open LocalTrialFramesFinal.Cell835
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell835.lower hep hpE) (LocalTrialFramesFinal.Cell835.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell835.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell835.right hep hpE)
end Cell835
namespace Cell836
open LocalTrialFramesFinal.Cell836
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell836.lower hep hpE) (LocalTrialFramesFinal.Cell836.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell836.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell836.right hep hpE)
end Cell836
namespace Cell837
open LocalTrialFramesFinal.Cell837
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell837.lower hep hpE) (LocalTrialFramesFinal.Cell837.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell837.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell837.right hep hpE)
end Cell837
namespace Cell838
open LocalTrialFramesFinal.Cell838
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell838.lower hep hpE) (LocalTrialFramesFinal.Cell838.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell838.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell838.right hep hpE)
end Cell838
namespace Cell839
open LocalTrialFramesFinal.Cell839
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell839.lower hep hpE) (LocalTrialFramesFinal.Cell839.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell839.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell839.right hep hpE)
end Cell839
namespace Cell840
open LocalTrialFramesFinal.Cell840
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell840.lower hep hpE) (LocalTrialFramesFinal.Cell840.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell840.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell840.right hep hpE)
end Cell840
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
