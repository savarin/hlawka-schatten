module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell541
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell542
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell543
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell544
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell545
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell546
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell547
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell548
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell549
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell550
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell551
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell552
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell541
open LocalTrialFramesFinal.Cell541
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell541.lower hep hpE) (LocalTrialFramesFinal.Cell541.left hep hpE)
  · right
    norm_num [parameters]
  · right
    norm_num [parameters]
end Cell541
namespace Cell542
open LocalTrialFramesFinal.Cell542
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell542.lower hep hpE) (LocalTrialFramesFinal.Cell542.left hep hpE)
  · right
    norm_num [parameters]
  · right
    norm_num [parameters]
end Cell542
namespace Cell543
open LocalTrialFramesFinal.Cell543
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell543.lower hep hpE) (LocalTrialFramesFinal.Cell543.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell543.upper hep hpE)
  · right
    norm_num [parameters]
end Cell543
namespace Cell544
open LocalTrialFramesFinal.Cell544
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell544.lower hep hpE) (LocalTrialFramesFinal.Cell544.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell544.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell544.right hep hpE)
end Cell544
namespace Cell545
open LocalTrialFramesFinal.Cell545
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell545.lower hep hpE) (LocalTrialFramesFinal.Cell545.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell545.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell545.right hep hpE)
end Cell545
namespace Cell546
open LocalTrialFramesFinal.Cell546
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell546.lower hep hpE) (LocalTrialFramesFinal.Cell546.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell546.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell546.right hep hpE)
end Cell546
namespace Cell547
open LocalTrialFramesFinal.Cell547
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell547.lower hep hpE) (LocalTrialFramesFinal.Cell547.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell547.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell547.right hep hpE)
end Cell547
namespace Cell548
open LocalTrialFramesFinal.Cell548
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell548.lower hep hpE) (LocalTrialFramesFinal.Cell548.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell548.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell548.right hep hpE)
end Cell548
namespace Cell549
open LocalTrialFramesFinal.Cell549
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell549.lower hep hpE) (LocalTrialFramesFinal.Cell549.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell549.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell549.right hep hpE)
end Cell549
namespace Cell550
open LocalTrialFramesFinal.Cell550
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell550.lower hep hpE) (LocalTrialFramesFinal.Cell550.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell550.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell550.right hep hpE)
end Cell550
namespace Cell551
open LocalTrialFramesFinal.Cell551
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell551.lower hep hpE) (LocalTrialFramesFinal.Cell551.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell551.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell551.right hep hpE)
end Cell551
namespace Cell552
open LocalTrialFramesFinal.Cell552
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell552.lower hep hpE) (LocalTrialFramesFinal.Cell552.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell552.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell552.right hep hpE)
end Cell552
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
