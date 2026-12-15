/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialFactors
public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialEnvelopeAnchor

/-! # Fixed-trial transfer on the whole closed upper ray

The actual cyclic reciprocal lies below the decreasing two-factor
envelope. The initial envelope, not the initial actual ratio, is paid.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
open HlawkaSchatten.DiagonalConstruction

theorem trial_numerator_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < 3 * cyclicA p (73 / 100 : ℝ) - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) := by
  have h := mul_pos (size_pos p) (second_denominator_pos hp)
  have he : cyclicA p (73 / 100 : ℝ) *
      (3 - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) / cyclicA p (73 / 100 : ℝ)) =
      3 * cyclicA p (73 / 100 : ℝ) - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) := by
    field_simp [(size_pos p).ne'] <;> ring
  rwa [he] at h

theorem trial_ratio_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < cyclicRatio p (73 / 100 : ℝ) := by
  have hp1 : 1 < p := by linarith only [hp]
  unfold cyclicRatio
  apply div_pos
  · have h := trial_numerator_pos hp
    norm_num only [show |2 - (73 / 100 : ℝ)| = (127 / 100 : ℝ) by norm_num]
    nlinarith only [h]
  · exact cyclic_denominator_pos hp1 (by norm_num)

private theorem cyclicB_ge_two {p : ℝ} (hp : 0 < p) : 2 ≤ cyclicB p (73 / 100 : ℝ) := by
  apply (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 2)
    (cyclicB_nonneg _ _) hp).mp
  rw [cyclicB_rpow hp]
  have h : (0 : ℝ) ≤ 2 * |1 - (73 / 100 : ℝ)| ^ p := by positivity
  linarith only [h]

theorem trial_reciprocal_le_base_envelope {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 / cyclicRatio p (73 / 100 : ℝ) ≤ base p * envelope p := by
  have hp0 : 0 < p := by linarith only [hp]
  have hb := cyclicB_ge_two hp0
  have hr : 1 / cyclicRatio p (73 / 100 : ℝ) =
      (6 * cyclicA p (73 / 100 : ℝ) - 3 * cyclicB p (73 / 100 : ℝ)) /
        (3 * cyclicA p (73 / 100 : ℝ) - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p)) := by
    norm_num only [cyclicRatio, one_div_div, one_mul,
      show |2 - (73 / 100 : ℝ)| = (127 / 100 : ℝ) by norm_num]
    congr 1 <;> ring
  rw [hr, base_mul_envelope hp]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (trial_numerator_pos hp).le

theorem trial_reciprocal_normalized_le {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (1 / cyclicRatio p (73 / 100 : ℝ)) / base p ≤ envelope p := by
  have hp0 : 0 < p := by linarith only [hp]
  apply (div_le_iff₀ (base_pos hp0)).mpr
  simpa only [mul_comm] using trial_reciprocal_le_base_envelope hp

theorem two_factor_chain {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (1 / cyclicRatio p (73 / 100 : ℝ)) / base p ≤ envelope p ∧
      envelope p ≤ envelope (17 / 4 : ℝ) ∧ envelope (17 / 4 : ℝ) < (2121 / 1000 : ℝ) :=
  ⟨trial_reciprocal_normalized_le hp,
    envelope_antitone (le_refl (17 / 4 : ℝ)) hp hp, anchor_envelope_lt⟩

theorem trial_reciprocal_bounds {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 / cyclicRatio p (73 / 100 : ℝ) < (2121 / 1000 : ℝ) * base p ∧
      1 / cyclicRatio p (73 / 100 : ℝ) < (639 / 1000 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  have henv := envelope_antitone (le_refl (17 / 4 : ℝ)) hp hp
  have hb := base_antitone (le_refl (17 / 4 : ℝ)) hp hp
  have htrial := trial_reciprocal_le_base_envelope hp
  constructor
  · have h := mul_lt_mul_of_pos_left (henv.trans_lt anchor_envelope_lt) (base_pos hp0)
    have hh : base p * envelope p < (2121 / 1000 : ℝ) * base p := by
      simpa only [mul_comm] using h
    exact htrial.trans_lt hh
  · have hprod : base p * envelope p ≤ base (17 / 4 : ℝ) * envelope (17 / 4 : ℝ) :=
      mul_le_mul hb henv (envelope_pos hp).le (base_pos (by norm_num : (0 : ℝ) < 17 / 4)).le
    exact (htrial.trans hprod).trans_lt anchor_absolute_lt

theorem inverse_cyclic_bounds {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 / cyclicConstant p < (2121 / 1000 : ℝ) * base p ∧
      1 / cyclicConstant p < (639 / 1000 : ℝ) := by
  have hp1 : 1 < p := by linarith only [hp]
  have hle : 1 / cyclicConstant p ≤ 1 / cyclicRatio p (73 / 100 : ℝ) :=
    one_div_le_one_div_of_le (trial_ratio_pos hp) (cyclicRatio_le_constant hp1 (by norm_num))
  exact ⟨hle.trans_lt (trial_reciprocal_bounds hp).1, hle.trans_lt (trial_reciprocal_bounds hp).2⟩

theorem inverse_cyclic_le_scaled_base {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 / cyclicConstant p ≤ (2121 / 1000 : ℝ) * (2 * (1 - (2 : ℝ) ^ (-(1 / p)))) := by
  exact (inverse_cyclic_bounds hp).1.le

end HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
