module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell745
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell746
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell747
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell748
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell749
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell750
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell751
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell752
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell753
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell754
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell755
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell756
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell745
open LocalTrialFramesFinal.Cell745
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell745.lower hep hpE) (LocalTrialFramesFinal.Cell745.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell745.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell745.right hep hpE)
end Cell745
namespace Cell746
open LocalTrialFramesFinal.Cell746
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell746.lower hep hpE) (LocalTrialFramesFinal.Cell746.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell746.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell746.right hep hpE)
end Cell746
namespace Cell747
open LocalTrialFramesFinal.Cell747
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell747.lower hep hpE) (LocalTrialFramesFinal.Cell747.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell747.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell747.right hep hpE)
end Cell747
namespace Cell748
open LocalTrialFramesFinal.Cell748
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell748.lower hep hpE) (LocalTrialFramesFinal.Cell748.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell748.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell748.right hep hpE)
end Cell748
namespace Cell749
open LocalTrialFramesFinal.Cell749
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell749.lower hep hpE) (LocalTrialFramesFinal.Cell749.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell749.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell749.right hep hpE)
end Cell749
namespace Cell750
open LocalTrialFramesFinal.Cell750
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell750.lower hep hpE) (LocalTrialFramesFinal.Cell750.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell750.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell750.right hep hpE)
end Cell750
namespace Cell751
open LocalTrialFramesFinal.Cell751
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell751.lower hep hpE) (LocalTrialFramesFinal.Cell751.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell751.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell751.right hep hpE)
end Cell751
namespace Cell752
open LocalTrialFramesFinal.Cell752
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell752.lower hep hpE) (LocalTrialFramesFinal.Cell752.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell752.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell752.right hep hpE)
end Cell752
namespace Cell753
open LocalTrialFramesFinal.Cell753
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell753.lower hep hpE) (LocalTrialFramesFinal.Cell753.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell753.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell753.right hep hpE)
end Cell753
namespace Cell754
open LocalTrialFramesFinal.Cell754
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell754.lower hep hpE) (LocalTrialFramesFinal.Cell754.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell754.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell754.right hep hpE)
end Cell754
namespace Cell755
open LocalTrialFramesFinal.Cell755
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell755.lower hep hpE) (LocalTrialFramesFinal.Cell755.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell755.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell755.right hep hpE)
end Cell755
namespace Cell756
open LocalTrialFramesFinal.Cell756
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell756.lower hep hpE) (LocalTrialFramesFinal.Cell756.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell756.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell756.right hep hpE)
end Cell756
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
