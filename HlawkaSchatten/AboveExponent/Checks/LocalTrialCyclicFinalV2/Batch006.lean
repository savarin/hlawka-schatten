module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell601
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell602
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell603
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell604
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell605
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell606
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell607
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell608
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell609
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell610
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell611
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell612
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell601
open LocalTrialFramesFinal.Cell601
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell601.lower hep hpE) (LocalTrialFramesFinal.Cell601.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell601.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell601.right hep hpE)
end Cell601
namespace Cell602
open LocalTrialFramesFinal.Cell602
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell602.lower hep hpE) (LocalTrialFramesFinal.Cell602.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell602.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell602.right hep hpE)
end Cell602
namespace Cell603
open LocalTrialFramesFinal.Cell603
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell603.lower hep hpE) (LocalTrialFramesFinal.Cell603.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell603.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell603.right hep hpE)
end Cell603
namespace Cell604
open LocalTrialFramesFinal.Cell604
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell604.lower hep hpE) (LocalTrialFramesFinal.Cell604.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell604.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell604.right hep hpE)
end Cell604
namespace Cell605
open LocalTrialFramesFinal.Cell605
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell605.lower hep hpE) (LocalTrialFramesFinal.Cell605.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell605.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell605.right hep hpE)
end Cell605
namespace Cell606
open LocalTrialFramesFinal.Cell606
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell606.lower hep hpE) (LocalTrialFramesFinal.Cell606.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell606.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell606.right hep hpE)
end Cell606
namespace Cell607
open LocalTrialFramesFinal.Cell607
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell607.lower hep hpE) (LocalTrialFramesFinal.Cell607.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell607.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell607.right hep hpE)
end Cell607
namespace Cell608
open LocalTrialFramesFinal.Cell608
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell608.lower hep hpE) (LocalTrialFramesFinal.Cell608.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell608.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell608.right hep hpE)
end Cell608
namespace Cell609
open LocalTrialFramesFinal.Cell609
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell609.lower hep hpE) (LocalTrialFramesFinal.Cell609.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell609.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell609.right hep hpE)
end Cell609
namespace Cell610
open LocalTrialFramesFinal.Cell610
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell610.lower hep hpE) (LocalTrialFramesFinal.Cell610.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell610.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell610.right hep hpE)
end Cell610
namespace Cell611
open LocalTrialFramesFinal.Cell611
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell611.lower hep hpE) (LocalTrialFramesFinal.Cell611.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell611.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell611.right hep hpE)
end Cell611
namespace Cell612
open LocalTrialFramesFinal.Cell612
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell612.lower hep hpE) (LocalTrialFramesFinal.Cell612.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell612.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell612.right hep hpE)
end Cell612
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
