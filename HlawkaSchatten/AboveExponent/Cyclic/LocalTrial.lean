/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Cyclic.ReferenceData
public import HlawkaSchatten.AboveExponent.Cyclic.CostCalculus
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local cyclic trial quotients

These facts concern a compact local trial interval. They make no
upstream global minimizing-branch assumption.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

noncomputable def localTrialDenominator (p t : ℝ) : ℝ :=
  cyclicA p t - (3 : ℝ) ^ (1 / p) * (2 - t) / 3

noncomputable def localTrialQuotient (p t : ℝ) : ℝ :=
  (2 * cyclicA p t - cyclicB p t) / localTrialDenominator p t

theorem localTrialDenominator_pos {p t : ℝ} (hp : criticalExponent < p)
    (ht : t ∈ Icc (7 / 10 : ℝ) 1) : 0 < localTrialDenominator p t := by
  have hp0 : 0 < p := by linarith [two_lt_criticalExponent]
  have htp : 0 ≤ t ^ p := Real.rpow_nonneg (by linarith [ht.1]) _
  have hM : 1 ≤ cyclicA p t := by
    unfold cyclicA
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (show (1 : ℝ) ≤ t ^ p + 2 by linarith only [htp]) (one_div_nonneg.mpr hp0.le)
  have hc := rpow_three_lt_three_halves hp
  have hfactor : 0 < 2 - t := by linarith [ht.2]
  have hprod : (3 : ℝ) ^ (1 / p) * (2 - t) < 3 := by
    calc
      _ < (3 / 2 : ℝ) * (2 - t) := mul_lt_mul_of_pos_right hc hfactor
      _ < 3 := by linarith [ht.1]
  unfold localTrialDenominator
  nlinarith only [hM, hprod]

theorem cyclicCost_eq_localTrialQuotient {p t : ℝ} (hp : criticalExponent < p)
    (ell : ℝ) (ht : t ∈ Icc (7 / 10 : ℝ) 1) :
    cyclicCostPerInput p ell t = localTrialDenominator p t * (localTrialQuotient p t - ell) := by
  have hd := (localTrialDenominator_pos hp ht).ne'
  unfold localTrialQuotient cyclicCostPerInput
  field_simp [hd]
  unfold localTrialDenominator
  ring

theorem continuousOn_localTrialQuotient {p : ℝ} (hp : criticalExponent < p) :
    ContinuousOn (localTrialQuotient p) (Icc (7 / 10 : ℝ) 1) := by
  have hp0 : 0 < p := by linarith [two_lt_criticalExponent]
  have hA : Continuous (cyclicA p) := by
    unfold cyclicA
    exact ((continuous_id.rpow_const (fun _ => Or.inr hp0.le)).add continuous_const).rpow_const
      (fun _ => Or.inr (one_div_nonneg.mpr hp0.le))
  have hB : Continuous (cyclicB p) := by
    unfold cyclicB
    exact ((continuous_const.mul ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ => Or.inr hp0.le))).add continuous_const).rpow_const
        (fun _ => Or.inr (one_div_nonneg.mpr hp0.le))
  have hD : Continuous (localTrialDenominator p) := by
    unfold localTrialDenominator
    exact hA.sub ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 3)
  unfold localTrialQuotient
  exact ((continuous_const.mul hA).sub hB).continuousOn.div hD.continuousOn
    (fun t ht => (localTrialDenominator_pos hp ht).ne')

theorem localTrialQuotient_one_lt_one {p : ℝ} (hp : criticalExponent < p) :
    localTrialQuotient p 1 < 1 := by
  have hp0 : 0 < p := by linarith [two_lt_criticalExponent]
  have hA : cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by norm_num [cyclicA]
  have hB : cyclicB p 1 = 2 := by
    simp only [cyclicB, sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_add]
    simpa only [one_div] using Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'
  have hc : cyclicCostPerInput p 1 1 < 0 := by
    unfold cyclicCostPerInput
    rw [hA, hB]
    have h := rpow_three_lt_three_halves hp
    nlinarith only [h]
  have ht : (1 : ℝ) ∈ Icc (7 / 10 : ℝ) 1 := by norm_num
  have he := cyclicCost_eq_localTrialQuotient hp 1 ht
  have hd := localTrialDenominator_pos hp ht
  rw [he] at hc
  nlinarith only [hc, hd]

end HlawkaSchatten.AboveExponent
