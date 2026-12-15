module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell793
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell794
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell795
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell796
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell797
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell798
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell799
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell800
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell801
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell802
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell803
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell804
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell793
open LocalTrialFramesFinal.Cell793
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell793.lower hep hpE) (LocalTrialFramesFinal.Cell793.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell793.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell793.right hep hpE)
end Cell793
namespace Cell794
open LocalTrialFramesFinal.Cell794
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell794.lower hep hpE) (LocalTrialFramesFinal.Cell794.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell794.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell794.right hep hpE)
end Cell794
namespace Cell795
open LocalTrialFramesFinal.Cell795
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell795.lower hep hpE) (LocalTrialFramesFinal.Cell795.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell795.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell795.right hep hpE)
end Cell795
namespace Cell796
open LocalTrialFramesFinal.Cell796
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell796.lower hep hpE) (LocalTrialFramesFinal.Cell796.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell796.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell796.right hep hpE)
end Cell796
namespace Cell797
open LocalTrialFramesFinal.Cell797
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell797.lower hep hpE) (LocalTrialFramesFinal.Cell797.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell797.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell797.right hep hpE)
end Cell797
namespace Cell798
open LocalTrialFramesFinal.Cell798
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell798.lower hep hpE) (LocalTrialFramesFinal.Cell798.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell798.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell798.right hep hpE)
end Cell798
namespace Cell799
open LocalTrialFramesFinal.Cell799
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell799.lower hep hpE) (LocalTrialFramesFinal.Cell799.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell799.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell799.right hep hpE)
end Cell799
namespace Cell800
open LocalTrialFramesFinal.Cell800
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell800.lower hep hpE) (LocalTrialFramesFinal.Cell800.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell800.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell800.right hep hpE)
end Cell800
namespace Cell801
open LocalTrialFramesFinal.Cell801
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell801.lower hep hpE) (LocalTrialFramesFinal.Cell801.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell801.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell801.right hep hpE)
end Cell801
namespace Cell802
open LocalTrialFramesFinal.Cell802
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell802.lower hep hpE) (LocalTrialFramesFinal.Cell802.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell802.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell802.right hep hpE)
end Cell802
namespace Cell803
open LocalTrialFramesFinal.Cell803
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell803.lower hep hpE) (LocalTrialFramesFinal.Cell803.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell803.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell803.right hep hpE)
end Cell803
namespace Cell804
open LocalTrialFramesFinal.Cell804
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell804.lower hep hpE) (LocalTrialFramesFinal.Cell804.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell804.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell804.right hep hpE)
end Cell804
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
