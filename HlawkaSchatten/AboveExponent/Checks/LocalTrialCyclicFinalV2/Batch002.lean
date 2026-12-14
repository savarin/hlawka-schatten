module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell553
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell554
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell555
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell556
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell557
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell558
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell559
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell560
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell561
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell562
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell563
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell564
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell553
open LocalTrialFramesFinal.Cell553
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell553.lower hep hpE) (LocalTrialFramesFinal.Cell553.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell553.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell553.right hep hpE)
end Cell553
namespace Cell554
open LocalTrialFramesFinal.Cell554
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell554.lower hep hpE) (LocalTrialFramesFinal.Cell554.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell554.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell554.right hep hpE)
end Cell554
namespace Cell555
open LocalTrialFramesFinal.Cell555
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell555.lower hep hpE) (LocalTrialFramesFinal.Cell555.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell555.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell555.right hep hpE)
end Cell555
namespace Cell556
open LocalTrialFramesFinal.Cell556
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell556.lower hep hpE) (LocalTrialFramesFinal.Cell556.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell556.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell556.right hep hpE)
end Cell556
namespace Cell557
open LocalTrialFramesFinal.Cell557
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell557.lower hep hpE) (LocalTrialFramesFinal.Cell557.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell557.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell557.right hep hpE)
end Cell557
namespace Cell558
open LocalTrialFramesFinal.Cell558
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell558.lower hep hpE) (LocalTrialFramesFinal.Cell558.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell558.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell558.right hep hpE)
end Cell558
namespace Cell559
open LocalTrialFramesFinal.Cell559
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell559.lower hep hpE) (LocalTrialFramesFinal.Cell559.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell559.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell559.right hep hpE)
end Cell559
namespace Cell560
open LocalTrialFramesFinal.Cell560
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell560.lower hep hpE) (LocalTrialFramesFinal.Cell560.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell560.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell560.right hep hpE)
end Cell560
namespace Cell561
open LocalTrialFramesFinal.Cell561
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell561.lower hep hpE) (LocalTrialFramesFinal.Cell561.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell561.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell561.right hep hpE)
end Cell561
namespace Cell562
open LocalTrialFramesFinal.Cell562
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell562.lower hep hpE) (LocalTrialFramesFinal.Cell562.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell562.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell562.right hep hpE)
end Cell562
namespace Cell563
open LocalTrialFramesFinal.Cell563
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell563.lower hep hpE) (LocalTrialFramesFinal.Cell563.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell563.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell563.right hep hpE)
end Cell563
namespace Cell564
open LocalTrialFramesFinal.Cell564
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell564.lower hep hpE) (LocalTrialFramesFinal.Cell564.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell564.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell564.right hep hpE)
end Cell564
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
