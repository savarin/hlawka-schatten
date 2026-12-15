module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicBinding
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell685
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell686
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell687
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell688
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell689
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell690
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell691
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell692
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell693
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell694
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell695
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinalV2.Cell696
/-! Actual stationary local trials from the same original finite graph/test payloads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
namespace Cell685
open LocalTrialFramesFinal.Cell685
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell685.lower hep hpE) (LocalTrialFramesFinal.Cell685.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell685.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell685.right hep hpE)
end Cell685
namespace Cell686
open LocalTrialFramesFinal.Cell686
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell686.lower hep hpE) (LocalTrialFramesFinal.Cell686.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell686.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell686.right hep hpE)
end Cell686
namespace Cell687
open LocalTrialFramesFinal.Cell687
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell687.lower hep hpE) (LocalTrialFramesFinal.Cell687.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell687.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell687.right hep hpE)
end Cell687
namespace Cell688
open LocalTrialFramesFinal.Cell688
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell688.lower hep hpE) (LocalTrialFramesFinal.Cell688.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell688.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell688.right hep hpE)
end Cell688
namespace Cell689
open LocalTrialFramesFinal.Cell689
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell689.lower hep hpE) (LocalTrialFramesFinal.Cell689.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell689.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell689.right hep hpE)
end Cell689
namespace Cell690
open LocalTrialFramesFinal.Cell690
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell690.lower hep hpE) (LocalTrialFramesFinal.Cell690.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell690.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell690.right hep hpE)
end Cell690
namespace Cell691
open LocalTrialFramesFinal.Cell691
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell691.lower hep hpE) (LocalTrialFramesFinal.Cell691.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell691.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell691.right hep hpE)
end Cell691
namespace Cell692
open LocalTrialFramesFinal.Cell692
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell692.lower hep hpE) (LocalTrialFramesFinal.Cell692.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell692.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell692.right hep hpE)
end Cell692
namespace Cell693
open LocalTrialFramesFinal.Cell693
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell693.lower hep hpE) (LocalTrialFramesFinal.Cell693.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell693.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell693.right hep hpE)
end Cell693
namespace Cell694
open LocalTrialFramesFinal.Cell694
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell694.lower hep hpE) (LocalTrialFramesFinal.Cell694.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell694.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell694.right hep hpE)
end Cell694
namespace Cell695
open LocalTrialFramesFinal.Cell695
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell695.lower hep hpE) (LocalTrialFramesFinal.Cell695.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell695.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell695.right hep hpE)
end Cell695
namespace Cell696
open LocalTrialFramesFinal.Cell696
theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell696.lower hep hpE) (LocalTrialFramesFinal.Cell696.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell696.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell696.right hep hpE)
end Cell696
end HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal
