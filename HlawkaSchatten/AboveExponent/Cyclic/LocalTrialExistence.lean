/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Cyclic.LocalTrialCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-! # Existence of a stationary local cyclic trial from four endpoint tests -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology

private theorem local_left_derivative_nonneg {g : ℝ → ℝ} {A B d : ℝ}
    (hAB : A < B) (hmin : ∀ t ∈ Icc A B, g A ≤ g t) (hd : HasDerivAt g d A) : 0 ≤ d := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply ge_of_tendsto hlim
  have hclose : ∀ᶠ t in 𝓝[>] A, t < B :=
    (eventually_lt_nhds hAB).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hclose] with t ht htb
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin t ⟨ht.le, htb.le⟩)) (sub_nonneg.mpr ht.le)

private theorem local_right_derivative_nonpos {g : ℝ → ℝ} {A B d : ℝ}
    (hAB : A < B) (hmin : ∀ t ∈ Icc A B, g B ≤ g t) (hd : HasDerivAt g d B) : d ≤ 0 := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  apply le_of_tendsto hlim
  have hclose : ∀ᶠ t in 𝓝[<] B, A < t :=
    (eventually_gt_nhds hAB).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hclose] with t ht hta
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin t ⟨hta.le, ht.le⟩)) (sub_nonpos.mpr ht.le)

/-- A local trial is constructed without any prior global minimizing-branch premise. -/
theorem exists_local_cyclic_trial {p A B l u : ℝ} (hp : criticalExponent < p)
    (hA : (7 / 10 : ℝ) < A) (hAB : A < B) (hB : B ≤ 1)
    (hl : 0 < l) (hlu : l ≤ u) (hu : u ≤ 1)
    (hline : 0 < (2 - l) *
      (cyclicA p A + (A ^ (p - 1) / cyclicA p A ^ (p - 1)) * (B - A)) +
        l * (3 : ℝ) ^ (1 / p) * (2 - B) / 3 - cyclicB p A)
    (hleft : cyclicCostSlope p l A < 0)
    (hupper : cyclicCostPerInput p u A ≤ 0 ∨ (B = 1 ∧ u = 1))
    (hright : 0 < cyclicCostSlope p u B ∨ B = 1) :
    ∃ tau m : ℝ, tau ∈ Ioo A B ∧ m ∈ Ioc l u ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := hA0.trans hAB
  have hA1 : A ≤ 1 := hAB.le.trans hB
  have hinc : Icc A B ⊆ Icc (7 / 10 : ℝ) 1 := fun t ht =>
    ⟨hA.le.trans ht.1, ht.2.trans hB⟩
  have hlinepos (t : ℝ) (ht : t ∈ Icc A B) : 0 < cyclicCostPerInput p l t := by
    have hY : 0 ≤ 2 * powerGradient p (1 - A) / cyclicB p A ^ (p - 1) := by
      unfold powerGradient
      apply div_nonneg _ (Real.rpow_nonneg (by unfold cyclicB; positivity) _)
      exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sub_nonneg.mpr hA1))
    have hc : (2 - l) * (A ^ (p - 1) / cyclicA p A ^ (p - 1)) -
        l * (3 : ℝ) ^ (1 / p) / 3 < 0 := by
      unfold cyclicCostSlope at hleft
      have he : (2 - l) * A ^ (p - 1) / cyclicA p A ^ (p - 1) =
          (2 - l) * (A ^ (p - 1) / cyclicA p A ^ (p - 1)) := by ring
      rw [he] at hleft
      linarith only [hleft, hY]
    have hmul := mul_nonneg_of_nonpos_of_nonpos hc.le (sub_nonpos.mpr ht.2)
    have hLo := cyclicCost_lower_line hp2 hA0 ht.1 (ht.2.trans hB)
      (show l ≤ 2 by linarith [hlu, hu])
    have hd : 0 < (2 - l) *
        (cyclicA p A + (A ^ (p - 1) / cyclicA p A ^ (p - 1)) * (t - A)) +
          l * (3 : ℝ) ^ (1 / p) * (2 - t) / 3 - cyclicB p A := by
      nlinarith only [hline, hmul]
    exact hd.trans_le hLo
  have hcf : ContinuousOn (localTrialQuotient p) (Icc A B) :=
    (continuousOn_localTrialQuotient hp).mono hinc
  obtain ⟨tau, htau, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hAB.le) hcf
  let m : ℝ := localTrialQuotient p tau
  have hm : l < m := by
    have hd := localTrialDenominator_pos hp (hinc htau)
    have he := cyclicCost_eq_localTrialQuotient hp l (hinc htau)
    have hprod : 0 < localTrialDenominator p tau * (m - l) := by
      rw [← he]
      exact hlinepos tau htau
    have hpos : 0 < m - l := pos_of_mul_pos_right hprod hd.le
    linarith
  have hgzero : cyclicCostPerInput p m tau = 0 := by
    rw [cyclicCost_eq_localTrialQuotient hp m (hinc htau)]
    dsimp [m]
    rw [sub_self, mul_zero]
  have hgmin (t : ℝ) (ht : t ∈ Icc A B) : 0 ≤ cyclicCostPerInput p m t := by
    rw [cyclicCost_eq_localTrialQuotient hp m (hinc ht)]
    exact mul_nonneg (localTrialDenominator_pos hp (hinc ht)).le (sub_nonneg.mpr (hmin ht))
  have hleftm : cyclicCostSlope p m A < 0 :=
    (cyclicCostSlope_antitone_weight hA0 hm.le).trans_lt hleft
  have hgA : 0 < cyclicCostPerInput p m A := by
    have hn := hgmin A ⟨le_rfl, hAB.le⟩
    by_contra hnot
    have hz : cyclicCostPerInput p m A = 0 := le_antisymm (le_of_not_gt hnot) hn
    have hder := local_left_derivative_nonneg hAB
      (fun t ht => by rw [hz]; exact hgmin t ht)
      (hasDerivAt_cyclicCostPerInput hp2 m hA0)
    linarith
  have hmu : m ≤ u ∧ m < 1 := by
    rcases hupper with htest | ⟨hBone, huone⟩
    · have hlt : m < u := by
        by_contra hnot
        have hdiff : cyclicCostPerInput p u A - cyclicCostPerInput p m A =
            (m - u) * localTrialDenominator p A := by
          unfold cyclicCostPerInput localTrialDenominator
          ring
        have hnonneg := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hnot))
          (localTrialDenominator_pos hp ⟨hA.le, hA1⟩).le
        nlinarith only [hdiff, hnonneg, hgA, htest]
      exact ⟨hlt.le, hlt.trans_le hu⟩
    · have htrial := localTrialQuotient_one_lt_one hp
      have hminone : m ≤ localTrialQuotient p 1 := by
        apply hmin
        rw [hBone]
        exact ⟨hA1, le_rfl⟩
      rw [huone]
      exact ⟨(hminone.trans_lt htrial).le, hminone.trans_lt htrial⟩
  have hrightm : 0 < cyclicCostSlope p m B := by
    rcases hright with htest | hBone
    · exact htest.trans_le (cyclicCostSlope_antitone_weight hB0 hmu.1)
    · rw [hBone, cyclicCostSlope_one hp2]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hmu.2)) (by positivity)
  have htauA : A < tau := by
    apply lt_of_le_of_ne htau.1
    intro he
    have hh : tau = A := he.symm
    rw [hh] at hgzero
    linarith
  have htauB : tau < B := by
    apply lt_of_le_of_ne htau.2
    intro he
    rw [he] at hgzero
    have hder := local_right_derivative_nonpos hAB
      (fun t ht => by rw [hgzero]; exact hgmin t ht)
      (hasDerivAt_cyclicCostPerInput hp2 m hB0)
    linarith
  have hming : IsMinOn (cyclicCostPerInput p m) (Icc A B) tau := by
    intro t ht
    rw [hgzero]
    exact hgmin t ht
  have hlocal : IsLocalMin (cyclicCostPerInput p m) tau :=
    hming.isLocalMin (Icc_mem_nhds htauA htauB)
  have hslope : cyclicCostSlope p m tau = 0 := hlocal.hasDerivAt_eq_zero
    (hasDerivAt_cyclicCostPerInput hp2 m (hA0.trans htauA))
  exact ⟨tau, m, ⟨htauA, htauB⟩, ⟨hm, hmu.1⟩, hmu.2, hgzero, hslope⟩

end HlawkaSchatten.AboveExponent
