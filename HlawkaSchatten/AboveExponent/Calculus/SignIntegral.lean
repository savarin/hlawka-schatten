/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Ring

/-!
# Monotone density comparison across one change of sign

Both actual products are integrable. The monotonicity domain omits the
lower endpoint and keeps the upper endpoint, including a cut at one.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus
open Set

theorem integral_sign_change_antitone {W h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t)
    (hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0)
    (hanti : AntitoneOn h (Ioc (0 : ℝ) 1))
    (hW : IntervalIntegrable W MeasureTheory.volume 0 1)
    (hWh : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1) :
    h c * (∫ t in (0 : ℝ)..1, W t) ≤ ∫ t in (0 : ℝ)..1, W t * h t := by
  calc
    h c * (∫ t in (0 : ℝ)..1, W t) = ∫ t in (0 : ℝ)..1, W t * h c := by
      rw [intervalIntegral.integral_mul_const]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        (hW.mul_const (h c)) hWh
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      rcases lt_trichotomy t c with hlt | heq | hgt
      · exact mul_le_mul_of_nonneg_left (hanti ht' hc hlt.le) (hleft t ⟨ht.1, hlt⟩)
      · subst t
        exact le_refl _
      · exact mul_le_mul_of_nonpos_left (hanti hc ht' hgt.le) (hright t ⟨hgt, ht.2⟩)

theorem integral_sign_change_monotone {W h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t)
    (hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0)
    (hmono : MonotoneOn h (Ioc (0 : ℝ) 1))
    (hW : IntervalIntegrable W MeasureTheory.volume 0 1)
    (hWh : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, W t * h t) ≤ h c * (∫ t in (0 : ℝ)..1, W t) := by
  calc
    (∫ t in (0 : ℝ)..1, W t * h t) ≤ ∫ t in (0 : ℝ)..1, W t * h c := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        hWh (hW.mul_const (h c))
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      rcases lt_trichotomy t c with hlt | heq | hgt
      · exact mul_le_mul_of_nonneg_left (hmono ht' hc hlt.le) (hleft t ⟨ht.1, hlt⟩)
      · subst t
        exact le_refl _
      · exact mul_le_mul_of_nonpos_left (hmono hc ht' hgt.le) (hright t ⟨hgt, ht.2⟩)
    _ = h c * (∫ t in (0 : ℝ)..1, W t) := by
      rw [intervalIntegral.integral_mul_const]
      ring

end HlawkaSchatten.AboveExponent.Calculus
