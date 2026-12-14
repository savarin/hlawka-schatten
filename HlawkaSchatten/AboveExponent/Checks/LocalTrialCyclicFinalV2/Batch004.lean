module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell577
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell578
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell579
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell580
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell581
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell582
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell583
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell584
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell585
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell586
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell587
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell588
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell577
open LocalTrialFramesFinal.Cell577
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell577.lower hep hpE) (LocalTrialFramesFinal.Cell577.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell577.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell577.right hep hpE)
end Cell577
namespace Cell578
open LocalTrialFramesFinal.Cell578
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell578.lower hep hpE) (LocalTrialFramesFinal.Cell578.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell578.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell578.right hep hpE)
end Cell578
namespace Cell579
open LocalTrialFramesFinal.Cell579
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell579.lower hep hpE) (LocalTrialFramesFinal.Cell579.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell579.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell579.right hep hpE)
end Cell579
namespace Cell580
open LocalTrialFramesFinal.Cell580
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell580.lower hep hpE) (LocalTrialFramesFinal.Cell580.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell580.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell580.right hep hpE)
end Cell580
namespace Cell581
open LocalTrialFramesFinal.Cell581
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell581.lower hep hpE) (LocalTrialFramesFinal.Cell581.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell581.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell581.right hep hpE)
end Cell581
namespace Cell582
open LocalTrialFramesFinal.Cell582
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell582.lower hep hpE) (LocalTrialFramesFinal.Cell582.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell582.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell582.right hep hpE)
end Cell582
namespace Cell583
open LocalTrialFramesFinal.Cell583
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell583.lower hep hpE) (LocalTrialFramesFinal.Cell583.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell583.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell583.right hep hpE)
end Cell583
namespace Cell584
open LocalTrialFramesFinal.Cell584
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell584.lower hep hpE) (LocalTrialFramesFinal.Cell584.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell584.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell584.right hep hpE)
end Cell584
namespace Cell585
open LocalTrialFramesFinal.Cell585
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell585.lower hep hpE) (LocalTrialFramesFinal.Cell585.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell585.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell585.right hep hpE)
end Cell585
namespace Cell586
open LocalTrialFramesFinal.Cell586
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell586.lower hep hpE) (LocalTrialFramesFinal.Cell586.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell586.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell586.right hep hpE)
end Cell586
namespace Cell587
open LocalTrialFramesFinal.Cell587
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell587.lower hep hpE) (LocalTrialFramesFinal.Cell587.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell587.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell587.right hep hpE)
end Cell587
namespace Cell588
open LocalTrialFramesFinal.Cell588
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell588.lower hep hpE) (LocalTrialFramesFinal.Cell588.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell588.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell588.right hep hpE)
end Cell588
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
