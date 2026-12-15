module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell781
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell782
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell783
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell784
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell785
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell786
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell787
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell788
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell789
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell790
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell791
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell792
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell781
open LocalTrialFramesFinal.Cell781
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell781.lower hep hpE) (LocalTrialFramesFinal.Cell781.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell781.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell781.right hep hpE)
end Cell781
namespace Cell782
open LocalTrialFramesFinal.Cell782
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell782.lower hep hpE) (LocalTrialFramesFinal.Cell782.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell782.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell782.right hep hpE)
end Cell782
namespace Cell783
open LocalTrialFramesFinal.Cell783
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell783.lower hep hpE) (LocalTrialFramesFinal.Cell783.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell783.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell783.right hep hpE)
end Cell783
namespace Cell784
open LocalTrialFramesFinal.Cell784
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell784.lower hep hpE) (LocalTrialFramesFinal.Cell784.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell784.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell784.right hep hpE)
end Cell784
namespace Cell785
open LocalTrialFramesFinal.Cell785
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell785.lower hep hpE) (LocalTrialFramesFinal.Cell785.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell785.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell785.right hep hpE)
end Cell785
namespace Cell786
open LocalTrialFramesFinal.Cell786
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell786.lower hep hpE) (LocalTrialFramesFinal.Cell786.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell786.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell786.right hep hpE)
end Cell786
namespace Cell787
open LocalTrialFramesFinal.Cell787
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell787.lower hep hpE) (LocalTrialFramesFinal.Cell787.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell787.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell787.right hep hpE)
end Cell787
namespace Cell788
open LocalTrialFramesFinal.Cell788
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell788.lower hep hpE) (LocalTrialFramesFinal.Cell788.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell788.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell788.right hep hpE)
end Cell788
namespace Cell789
open LocalTrialFramesFinal.Cell789
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell789.lower hep hpE) (LocalTrialFramesFinal.Cell789.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell789.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell789.right hep hpE)
end Cell789
namespace Cell790
open LocalTrialFramesFinal.Cell790
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell790.lower hep hpE) (LocalTrialFramesFinal.Cell790.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell790.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell790.right hep hpE)
end Cell790
namespace Cell791
open LocalTrialFramesFinal.Cell791
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell791.lower hep hpE) (LocalTrialFramesFinal.Cell791.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell791.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell791.right hep hpE)
end Cell791
namespace Cell792
open LocalTrialFramesFinal.Cell792
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell792.lower hep hpE) (LocalTrialFramesFinal.Cell792.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell792.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell792.right hep hpE)
end Cell792
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
