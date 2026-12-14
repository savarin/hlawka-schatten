module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell565
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell566
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell567
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell568
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell569
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell570
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell571
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell572
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell573
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell574
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell575
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell576
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell565
open LocalTrialFramesFinal.Cell565
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell565.lower hep hpE) (LocalTrialFramesFinal.Cell565.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell565.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell565.right hep hpE)
end Cell565
namespace Cell566
open LocalTrialFramesFinal.Cell566
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell566.lower hep hpE) (LocalTrialFramesFinal.Cell566.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell566.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell566.right hep hpE)
end Cell566
namespace Cell567
open LocalTrialFramesFinal.Cell567
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell567.lower hep hpE) (LocalTrialFramesFinal.Cell567.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell567.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell567.right hep hpE)
end Cell567
namespace Cell568
open LocalTrialFramesFinal.Cell568
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell568.lower hep hpE) (LocalTrialFramesFinal.Cell568.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell568.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell568.right hep hpE)
end Cell568
namespace Cell569
open LocalTrialFramesFinal.Cell569
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell569.lower hep hpE) (LocalTrialFramesFinal.Cell569.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell569.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell569.right hep hpE)
end Cell569
namespace Cell570
open LocalTrialFramesFinal.Cell570
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell570.lower hep hpE) (LocalTrialFramesFinal.Cell570.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell570.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell570.right hep hpE)
end Cell570
namespace Cell571
open LocalTrialFramesFinal.Cell571
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell571.lower hep hpE) (LocalTrialFramesFinal.Cell571.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell571.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell571.right hep hpE)
end Cell571
namespace Cell572
open LocalTrialFramesFinal.Cell572
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell572.lower hep hpE) (LocalTrialFramesFinal.Cell572.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell572.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell572.right hep hpE)
end Cell572
namespace Cell573
open LocalTrialFramesFinal.Cell573
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell573.lower hep hpE) (LocalTrialFramesFinal.Cell573.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell573.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell573.right hep hpE)
end Cell573
namespace Cell574
open LocalTrialFramesFinal.Cell574
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell574.lower hep hpE) (LocalTrialFramesFinal.Cell574.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell574.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell574.right hep hpE)
end Cell574
namespace Cell575
open LocalTrialFramesFinal.Cell575
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell575.lower hep hpE) (LocalTrialFramesFinal.Cell575.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell575.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell575.right hep hpE)
end Cell575
namespace Cell576
open LocalTrialFramesFinal.Cell576
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell576.lower hep hpE) (LocalTrialFramesFinal.Cell576.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell576.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell576.right hep hpE)
end Cell576
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
