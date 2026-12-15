module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell733
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell734
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell735
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell736
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell737
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell738
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell739
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell740
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell741
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell742
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell743
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell744
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell733
open LocalTrialFramesFinal.Cell733
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell733.lower hep hpE) (LocalTrialFramesFinal.Cell733.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell733.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell733.right hep hpE)
end Cell733
namespace Cell734
open LocalTrialFramesFinal.Cell734
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell734.lower hep hpE) (LocalTrialFramesFinal.Cell734.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell734.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell734.right hep hpE)
end Cell734
namespace Cell735
open LocalTrialFramesFinal.Cell735
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell735.lower hep hpE) (LocalTrialFramesFinal.Cell735.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell735.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell735.right hep hpE)
end Cell735
namespace Cell736
open LocalTrialFramesFinal.Cell736
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell736.lower hep hpE) (LocalTrialFramesFinal.Cell736.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell736.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell736.right hep hpE)
end Cell736
namespace Cell737
open LocalTrialFramesFinal.Cell737
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell737.lower hep hpE) (LocalTrialFramesFinal.Cell737.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell737.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell737.right hep hpE)
end Cell737
namespace Cell738
open LocalTrialFramesFinal.Cell738
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell738.lower hep hpE) (LocalTrialFramesFinal.Cell738.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell738.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell738.right hep hpE)
end Cell738
namespace Cell739
open LocalTrialFramesFinal.Cell739
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell739.lower hep hpE) (LocalTrialFramesFinal.Cell739.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell739.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell739.right hep hpE)
end Cell739
namespace Cell740
open LocalTrialFramesFinal.Cell740
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell740.lower hep hpE) (LocalTrialFramesFinal.Cell740.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell740.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell740.right hep hpE)
end Cell740
namespace Cell741
open LocalTrialFramesFinal.Cell741
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell741.lower hep hpE) (LocalTrialFramesFinal.Cell741.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell741.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell741.right hep hpE)
end Cell741
namespace Cell742
open LocalTrialFramesFinal.Cell742
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell742.lower hep hpE) (LocalTrialFramesFinal.Cell742.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell742.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell742.right hep hpE)
end Cell742
namespace Cell743
open LocalTrialFramesFinal.Cell743
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell743.lower hep hpE) (LocalTrialFramesFinal.Cell743.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell743.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell743.right hep hpE)
end Cell743
namespace Cell744
open LocalTrialFramesFinal.Cell744
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell744.lower hep hpE) (LocalTrialFramesFinal.Cell744.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell744.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell744.right hep hpE)
end Cell744
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
