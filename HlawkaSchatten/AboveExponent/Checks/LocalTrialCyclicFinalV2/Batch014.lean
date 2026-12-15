module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell697
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell698
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell699
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell700
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell701
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell702
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell703
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell704
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell705
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell706
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell707
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell708
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell697
open LocalTrialFramesFinal.Cell697
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell697.lower hep hpE) (LocalTrialFramesFinal.Cell697.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell697.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell697.right hep hpE)
end Cell697
namespace Cell698
open LocalTrialFramesFinal.Cell698
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell698.lower hep hpE) (LocalTrialFramesFinal.Cell698.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell698.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell698.right hep hpE)
end Cell698
namespace Cell699
open LocalTrialFramesFinal.Cell699
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell699.lower hep hpE) (LocalTrialFramesFinal.Cell699.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell699.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell699.right hep hpE)
end Cell699
namespace Cell700
open LocalTrialFramesFinal.Cell700
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell700.lower hep hpE) (LocalTrialFramesFinal.Cell700.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell700.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell700.right hep hpE)
end Cell700
namespace Cell701
open LocalTrialFramesFinal.Cell701
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell701.lower hep hpE) (LocalTrialFramesFinal.Cell701.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell701.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell701.right hep hpE)
end Cell701
namespace Cell702
open LocalTrialFramesFinal.Cell702
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell702.lower hep hpE) (LocalTrialFramesFinal.Cell702.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell702.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell702.right hep hpE)
end Cell702
namespace Cell703
open LocalTrialFramesFinal.Cell703
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell703.lower hep hpE) (LocalTrialFramesFinal.Cell703.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell703.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell703.right hep hpE)
end Cell703
namespace Cell704
open LocalTrialFramesFinal.Cell704
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell704.lower hep hpE) (LocalTrialFramesFinal.Cell704.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell704.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell704.right hep hpE)
end Cell704
namespace Cell705
open LocalTrialFramesFinal.Cell705
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell705.lower hep hpE) (LocalTrialFramesFinal.Cell705.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell705.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell705.right hep hpE)
end Cell705
namespace Cell706
open LocalTrialFramesFinal.Cell706
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell706.lower hep hpE) (LocalTrialFramesFinal.Cell706.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell706.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell706.right hep hpE)
end Cell706
namespace Cell707
open LocalTrialFramesFinal.Cell707
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell707.lower hep hpE) (LocalTrialFramesFinal.Cell707.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell707.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell707.right hep hpE)
end Cell707
namespace Cell708
open LocalTrialFramesFinal.Cell708
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell708.lower hep hpE) (LocalTrialFramesFinal.Cell708.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell708.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell708.right hep hpE)
end Cell708
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
