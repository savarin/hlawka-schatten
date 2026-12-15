module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell661
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell662
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell663
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell664
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell665
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell666
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell667
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell668
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell669
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell670
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell671
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell672
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell661
open LocalTrialFramesFinal.Cell661
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell661.lower hep hpE) (LocalTrialFramesFinal.Cell661.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell661.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell661.right hep hpE)
end Cell661
namespace Cell662
open LocalTrialFramesFinal.Cell662
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell662.lower hep hpE) (LocalTrialFramesFinal.Cell662.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell662.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell662.right hep hpE)
end Cell662
namespace Cell663
open LocalTrialFramesFinal.Cell663
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell663.lower hep hpE) (LocalTrialFramesFinal.Cell663.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell663.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell663.right hep hpE)
end Cell663
namespace Cell664
open LocalTrialFramesFinal.Cell664
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell664.lower hep hpE) (LocalTrialFramesFinal.Cell664.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell664.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell664.right hep hpE)
end Cell664
namespace Cell665
open LocalTrialFramesFinal.Cell665
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell665.lower hep hpE) (LocalTrialFramesFinal.Cell665.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell665.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell665.right hep hpE)
end Cell665
namespace Cell666
open LocalTrialFramesFinal.Cell666
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell666.lower hep hpE) (LocalTrialFramesFinal.Cell666.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell666.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell666.right hep hpE)
end Cell666
namespace Cell667
open LocalTrialFramesFinal.Cell667
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell667.lower hep hpE) (LocalTrialFramesFinal.Cell667.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell667.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell667.right hep hpE)
end Cell667
namespace Cell668
open LocalTrialFramesFinal.Cell668
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell668.lower hep hpE) (LocalTrialFramesFinal.Cell668.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell668.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell668.right hep hpE)
end Cell668
namespace Cell669
open LocalTrialFramesFinal.Cell669
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell669.lower hep hpE) (LocalTrialFramesFinal.Cell669.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell669.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell669.right hep hpE)
end Cell669
namespace Cell670
open LocalTrialFramesFinal.Cell670
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell670.lower hep hpE) (LocalTrialFramesFinal.Cell670.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell670.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell670.right hep hpE)
end Cell670
namespace Cell671
open LocalTrialFramesFinal.Cell671
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell671.lower hep hpE) (LocalTrialFramesFinal.Cell671.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell671.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell671.right hep hpE)
end Cell671
namespace Cell672
open LocalTrialFramesFinal.Cell672
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell672.lower hep hpE) (LocalTrialFramesFinal.Cell672.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell672.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell672.right hep hpE)
end Cell672
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
