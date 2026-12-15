module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell709
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell710
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell711
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell712
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell713
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell714
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell715
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell716
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell717
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell718
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell719
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell720
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell709
open LocalTrialFramesFinal.Cell709
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell709.lower hep hpE) (LocalTrialFramesFinal.Cell709.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell709.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell709.right hep hpE)
end Cell709
namespace Cell710
open LocalTrialFramesFinal.Cell710
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell710.lower hep hpE) (LocalTrialFramesFinal.Cell710.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell710.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell710.right hep hpE)
end Cell710
namespace Cell711
open LocalTrialFramesFinal.Cell711
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell711.lower hep hpE) (LocalTrialFramesFinal.Cell711.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell711.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell711.right hep hpE)
end Cell711
namespace Cell712
open LocalTrialFramesFinal.Cell712
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell712.lower hep hpE) (LocalTrialFramesFinal.Cell712.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell712.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell712.right hep hpE)
end Cell712
namespace Cell713
open LocalTrialFramesFinal.Cell713
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell713.lower hep hpE) (LocalTrialFramesFinal.Cell713.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell713.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell713.right hep hpE)
end Cell713
namespace Cell714
open LocalTrialFramesFinal.Cell714
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell714.lower hep hpE) (LocalTrialFramesFinal.Cell714.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell714.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell714.right hep hpE)
end Cell714
namespace Cell715
open LocalTrialFramesFinal.Cell715
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell715.lower hep hpE) (LocalTrialFramesFinal.Cell715.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell715.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell715.right hep hpE)
end Cell715
namespace Cell716
open LocalTrialFramesFinal.Cell716
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell716.lower hep hpE) (LocalTrialFramesFinal.Cell716.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell716.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell716.right hep hpE)
end Cell716
namespace Cell717
open LocalTrialFramesFinal.Cell717
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell717.lower hep hpE) (LocalTrialFramesFinal.Cell717.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell717.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell717.right hep hpE)
end Cell717
namespace Cell718
open LocalTrialFramesFinal.Cell718
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell718.lower hep hpE) (LocalTrialFramesFinal.Cell718.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell718.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell718.right hep hpE)
end Cell718
namespace Cell719
open LocalTrialFramesFinal.Cell719
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell719.lower hep hpE) (LocalTrialFramesFinal.Cell719.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell719.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell719.right hep hpE)
end Cell719
namespace Cell720
open LocalTrialFramesFinal.Cell720
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell720.lower hep hpE) (LocalTrialFramesFinal.Cell720.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell720.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell720.right hep hpE)
end Cell720
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
