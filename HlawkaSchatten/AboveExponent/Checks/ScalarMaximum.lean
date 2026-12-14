/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Intervals
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Closed-interval upper bounds from stationary points

Every interior stationary point must be paid. A finite collection of
brackets is useful only with a complete coverage proof and bounds on
every real point of each bracket inside the source interval.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.ScalarMaximum

open Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval

/-- Endpoints and every interior stationary value control the whole closed interval. -/
theorem le_of_endpoints_stationary {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (ha : f a ≤ M) (hb : f b ≤ M)
    (hcrit : ∀ c ∈ Ioo a b, deriv f c = 0 → f c ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ M := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcont
  have hcM : f c ≤ M := by
    by_cases hca : c = a
    · simpa only [hca] using ha
    by_cases hcb : c = b
    · simpa only [hcb] using hb
    have hac : a < c := lt_of_le_of_ne hc.1 (Ne.symm hca)
    have hcb' : c < b := lt_of_le_of_ne hc.2 hcb
    have hlocal : IsLocalMax f c := hmax.isLocalMax (Icc_mem_nhds hac hcb')
    have hdc : DifferentiableAt ℝ f c :=
      (hdiff c ⟨hac, hcb'⟩).differentiableAt (isOpen_Ioo.mem_nhds ⟨hac, hcb'⟩)
    exact hcrit c ⟨hac, hcb'⟩ (hlocal.hasDerivAt_eq_zero hdc.hasDerivAt)
  exact (hmax hx).trans hcM

/-- A complete closed critical-bracket cover supplies the stationary-value premise. -/
theorem le_of_critical_brackets {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (ha : f a ≤ M) (hb : f b ≤ M) (B : Finset RatBounds)
    (_hvalid : ∀ J ∈ B, Valid J)
    (hcover : ∀ c ∈ Ioo a b, deriv f c = 0 → ∃ J ∈ B, Contains J c)
    (hbound : ∀ J ∈ B, ∀ c ∈ Icc a b, Contains J c → f c ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ M := by
  apply le_of_endpoints_stationary hab hcont hdiff ha hb ?_ hx
  intro c hc hd
  obtain ⟨J, hJ, hcontains⟩ := hcover c hc hd
  exact hbound J hJ c ⟨hc.1.le, hc.2.le⟩ hcontains

end HlawkaSchatten.AboveExponent.Checks.ScalarMaximum
