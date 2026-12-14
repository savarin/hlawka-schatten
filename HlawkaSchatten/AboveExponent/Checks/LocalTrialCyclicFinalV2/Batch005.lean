module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell589
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell590
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell591
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell592
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell593
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell594
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell595
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell596
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell597
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell598
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell599
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell600
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell589
open LocalTrialFramesFinal.Cell589
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell589.lower hep hpE) (LocalTrialFramesFinal.Cell589.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell589.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell589.right hep hpE)
end Cell589
namespace Cell590
open LocalTrialFramesFinal.Cell590
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell590.lower hep hpE) (LocalTrialFramesFinal.Cell590.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell590.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell590.right hep hpE)
end Cell590
namespace Cell591
open LocalTrialFramesFinal.Cell591
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell591.lower hep hpE) (LocalTrialFramesFinal.Cell591.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell591.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell591.right hep hpE)
end Cell591
namespace Cell592
open LocalTrialFramesFinal.Cell592
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell592.lower hep hpE) (LocalTrialFramesFinal.Cell592.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell592.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell592.right hep hpE)
end Cell592
namespace Cell593
open LocalTrialFramesFinal.Cell593
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell593.lower hep hpE) (LocalTrialFramesFinal.Cell593.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell593.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell593.right hep hpE)
end Cell593
namespace Cell594
open LocalTrialFramesFinal.Cell594
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell594.lower hep hpE) (LocalTrialFramesFinal.Cell594.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell594.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell594.right hep hpE)
end Cell594
namespace Cell595
open LocalTrialFramesFinal.Cell595
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell595.lower hep hpE) (LocalTrialFramesFinal.Cell595.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell595.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell595.right hep hpE)
end Cell595
namespace Cell596
open LocalTrialFramesFinal.Cell596
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell596.lower hep hpE) (LocalTrialFramesFinal.Cell596.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell596.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell596.right hep hpE)
end Cell596
namespace Cell597
open LocalTrialFramesFinal.Cell597
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell597.lower hep hpE) (LocalTrialFramesFinal.Cell597.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell597.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell597.right hep hpE)
end Cell597
namespace Cell598
open LocalTrialFramesFinal.Cell598
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell598.lower hep hpE) (LocalTrialFramesFinal.Cell598.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell598.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell598.right hep hpE)
end Cell598
namespace Cell599
open LocalTrialFramesFinal.Cell599
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell599.lower hep hpE) (LocalTrialFramesFinal.Cell599.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell599.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell599.right hep hpE)
end Cell599
namespace Cell600
open LocalTrialFramesFinal.Cell600
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell600.lower hep hpE) (LocalTrialFramesFinal.Cell600.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell600.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell600.right hep hpE)
end Cell600
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
