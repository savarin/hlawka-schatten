/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarValues
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Continuity and the closed zero-root value of the actual scalar equation. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem continuousOn_scalarTrialPhi {p b : ℝ} (hp : 1 < p) (hb : b ≤ 3 / 20) :
    ContinuousOn (scalarTrialPhi p) (Icc (0 : ℝ) b) := by
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ p - 1 := by linarith
  have hg : 0 ≤ scalarTrialGamma p := div_nonneg hs hp0.le
  have hparam : Continuous scalarTrialParameter := by unfold scalarTrialParameter; fun_prop
  have hT : Continuous (scalarTrialT p) := hparam.rpow_const (fun _r => Or.inr hs)
  have hR : Continuous (scalarTrialR p) := continuous_id.rpow_const (fun _r => Or.inr hs)
  have hM : Continuous (scalarInputBase p) :=
    continuous_const.add (hparam.rpow_const (fun _r => Or.inr hp0.le))
  have hN : Continuous (scalarPairBase p) :=
    continuous_const.add (continuous_const.mul (continuous_id.rpow_const (fun _r => Or.inr hp0.le)))
  have hW : Continuous (scalarTrialW p) := (hM.div_const 3).rpow_const (fun _r => Or.inr hg)
  have hD : Continuous (scalarTrialDeltaFactor p) :=
    continuous_const.mul (hN.rpow_const (fun _r => Or.inr hg))
  have hden (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) : 1 + scalarTrialT p r ≠ 0 := by
    have ht := (scalarTrial_positive (p := p) hr.1 (hr.2.trans hb)).1
    have hTp : 0 < scalarTrialT p r := Real.rpow_pos_of_pos ht _
    linarith only [hTp]
  have hQ : ContinuousOn
      (fun r => (1 - scalarTrialW p r) * (1 - scalarTrialR p r) /
        (1 + scalarTrialT p r)) (Icc (0 : ℝ) b) :=
    ((continuous_const.sub hW).mul (continuous_const.sub hR)).continuousOn.div
      (continuous_const.add hT).continuousOn hden
  exact ((hQ.sub hR.continuousOn).add hD.continuousOn).sub continuous_const.continuousOn

theorem scalarTrialPhi_zero {p : ℝ} (hp : 1 < p) :
    scalarTrialPhi p 0 = 2 * (3 : ℝ) ^ (1 / p) / 3 - 1 := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith : 0 < p)
  have hs : p - 1 ≠ 0 := ne_of_gt (by linarith : 0 < p - 1)
  simp [scalarTrialPhi, stationaryScalarPhi, scalarTrialW, scalarTrialDeltaFactor,
    scalarTrialT, scalarTrialR, scalarInputBase, scalarPairBase, scalarTrialParameter,
    Real.zero_rpow hp0, Real.zero_rpow hs,
    show ((2 : ℝ) + 1) / 3 = 1 by norm_num, Real.one_rpow]

end HlawkaSchatten.AboveExponent.Uniform
