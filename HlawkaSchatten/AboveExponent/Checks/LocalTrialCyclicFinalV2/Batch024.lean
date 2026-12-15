module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell817
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell818
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell819
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell820
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell821
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell822
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell823
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell824
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell825
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell826
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell827
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell828
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell817
open LocalTrialFramesFinal.Cell817
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell817.lower hep hpE) (LocalTrialFramesFinal.Cell817.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell817.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell817.right hep hpE)
end Cell817
namespace Cell818
open LocalTrialFramesFinal.Cell818
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell818.lower hep hpE) (LocalTrialFramesFinal.Cell818.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell818.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell818.right hep hpE)
end Cell818
namespace Cell819
open LocalTrialFramesFinal.Cell819
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell819.lower hep hpE) (LocalTrialFramesFinal.Cell819.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell819.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell819.right hep hpE)
end Cell819
namespace Cell820
open LocalTrialFramesFinal.Cell820
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell820.lower hep hpE) (LocalTrialFramesFinal.Cell820.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell820.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell820.right hep hpE)
end Cell820
namespace Cell821
open LocalTrialFramesFinal.Cell821
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell821.lower hep hpE) (LocalTrialFramesFinal.Cell821.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell821.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell821.right hep hpE)
end Cell821
namespace Cell822
open LocalTrialFramesFinal.Cell822
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell822.lower hep hpE) (LocalTrialFramesFinal.Cell822.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell822.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell822.right hep hpE)
end Cell822
namespace Cell823
open LocalTrialFramesFinal.Cell823
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell823.lower hep hpE) (LocalTrialFramesFinal.Cell823.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell823.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell823.right hep hpE)
end Cell823
namespace Cell824
open LocalTrialFramesFinal.Cell824
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell824.lower hep hpE) (LocalTrialFramesFinal.Cell824.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell824.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell824.right hep hpE)
end Cell824
namespace Cell825
open LocalTrialFramesFinal.Cell825
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell825.lower hep hpE) (LocalTrialFramesFinal.Cell825.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell825.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell825.right hep hpE)
end Cell825
namespace Cell826
open LocalTrialFramesFinal.Cell826
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell826.lower hep hpE) (LocalTrialFramesFinal.Cell826.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell826.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell826.right hep hpE)
end Cell826
namespace Cell827
open LocalTrialFramesFinal.Cell827
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell827.lower hep hpE) (LocalTrialFramesFinal.Cell827.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell827.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell827.right hep hpE)
end Cell827
namespace Cell828
open LocalTrialFramesFinal.Cell828
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell828.lower hep hpE) (LocalTrialFramesFinal.Cell828.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell828.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell828.right hep hpE)
end Cell828
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
