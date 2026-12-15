/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHeadLog
/-! # Original Q4 endpoint decay for the negative off-pair reserve -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def separationPowerDecay (p : ℝ) : ℝ := p * (69 / 100 : ℝ) ^ (p - 1)

theorem separation_power_decay_hasDerivAt_neg {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ r : ℝ, HasDerivAt separationPowerDecay r p ∧ r < 0 := by
  have hp0 : 0 < p := by linarith only [hp]
  let u := (69 / 100 : ℝ)
  have hu : 0 < u := by norm_num [u]
  have hd := (hasDerivAt_id p).mul
    (HasDerivAt.const_rpow hu ((hasDerivAt_id p).sub_const 1))
  have he : HasDerivAt separationPowerDecay
      (u ^ (p - 1) * (1 + p * Real.log u)) p := by
    convert! hd using 1 <;> simp only [separationPowerDecay, id_eq, one_mul, sub_zero] <;> ring
  have hl : Real.log u ≤ -(31 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hu
    dsimp only [u] at h
    linarith only [h]
  have hm := mul_le_mul_of_nonneg_left hl hp0.le
  have hn : 1 + p * Real.log u < 0 := by linarith only [hm, hp]
  exact ⟨_, he, mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu _) hn⟩

theorem separation_power_decay_antitone : AntitoneOn separationPowerDecay (Ici (17 / 4 : ℝ)) := by
  apply (strictAntiOn_of_deriv_neg (convex_Ici (17 / 4 : ℝ)) ?_ ?_).antitoneOn
  · intro p hp
    obtain ⟨r, hd, hr⟩ := separation_power_decay_hasDerivAt_neg hp
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hd, hr⟩ := separation_power_decay_hasDerivAt_neg (interior_subset hp)
    rwa [hd.deriv]

theorem separation_negative_endpoint {p ell : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : 0 < ell) (hpl : (47 / 25 : ℝ) ≤ p * ell) :
    ell * (1 - (57 / 100 : ℝ) * (69 / 100 : ℝ)) ^ (p - 1) +
      (69 / 100 : ℝ) ^ (p - 1) ≤ ell := by
  have hdec := separation_power_decay_antitone
    (show (17 / 4 : ℝ) ∈ Ici (17 / 4 : ℝ) from le_rfl) hp hp
  have hroot := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 69 / 100) (by norm_num : (69 / 100 : ℝ) ≤ 1)
    (by norm_num : (3 : ℝ) ≤ (17 / 4 : ℝ) - 1)
  norm_num [Real.rpow_natCast] at hroot
  have hu : p * (69 / 100 : ℝ) ^ (p - 1) ≤ (17 / 4 : ℝ) * (69 / 100 : ℝ) ^ (3 : ℕ) := by
    dsimp only [separationPowerDecay] at hdec
    nlinarith only [hdec, hroot]
  have hm := mul_le_mul_of_nonneg_left hu hell.le
  have hpow : 0 ≤ (69 / 100 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  have hplm := mul_le_mul_of_nonneg_right hpl hpow
  have hv := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 1 - (57 / 100 : ℝ) * (69 / 100 : ℝ))
    (by norm_num : 1 - (57 / 100 : ℝ) * (69 / 100 : ℝ) ≤ 1)
    (by linarith only [hp] : (3 : ℝ) ≤ p - 1)
  norm_num [Real.rpow_natCast] at hv
  have hvm := mul_le_mul_of_nonneg_left hv hell.le
  nlinarith only [hm, hplm, hvm, hell]

end HlawkaSchatten.AboveExponent.UpperRay
