/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.CurvatureChoice

/-! # The original maximum of fallback and projected-root coefficients -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem physical_selection_weaken {p n A k K E : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hK : K ≤ k)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 ≤ Y i)
    (hbound : ∃ f : ℝ, (A * k / n) *
      (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤ E) :
    ∃ f : ℝ, (A * K / n) *
      (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤ E := by
  obtain ⟨f, hf⟩ := hbound
  refine ⟨f, le_trans ?_ hf⟩
  apply mul_le_mul_of_nonneg_right
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK hA) hn.le
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hY i) _) (sq_nonneg _)

/-- The checked lower-branch selector pays an actual physical estimate at the chosen length. -/
theorem skewSupport_physical_selected_lower {p v n m A theta H0 alpha0 g0 m0 L : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1/4 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v*n = theta*m)
    (hH0 : 0 < H0) (hH : H0 ≤ curvatureHalfWeight p v)
    (halpha : curvatureLowerAlpha p v ≤ alpha0)
    (hg0 : 0 < g0) (hg : g0 ≤ (p-1)/p) (hm0 : 0 < m0) (hL : 0 ≤ L)
    (hdisc : L^2 ≤ H0^2 - alpha0^2/(m0*g0^2))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i)^p) :
    ∃ f : ℝ, (A * max (H0-alpha0) ((H0+L)/2) / n) *
      (∑ i, (Y i)^(p-2) * (n*(X i-Y i)-f*Y i)^2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have ha : 0 ≤ curvatureLowerAlpha p v := by
    have h1 : 0 ≤ p-1 := by linarith
    have h2 : 0 ≤ p-2 := by linarith
    have h3 : 0 ≤ 1-2*v := by linarith
    have h4 : 0 ≤ 3-p := by linarith
    unfold curvatureLowerAlpha
    positivity
  obtain ⟨hkr, hkrH, hkrpoly⟩ := curvature_root_choice hH0 hg0 hm0 hL hdisc
  obtain ⟨hkH, hkpoly⟩ := curvature_guard_mono hkr hkrH hH ha halpha hg0 hg hm0 le_rfl hkrpoly
  by_cases hc : H0-alpha0 ≤ (H0+L)/2
  · rw [max_eq_right hc]
    exact skewSupport_physical_lower hp hp3 hv0 hv1 hn hm hA hratio hkr hkH hm0 hkpoly
      X Y hX hY hXp hYp hmass
  · have hkr0 : 0 < (H0+L)/2 := hkr
    have hcf : H0-alpha0 ≤ curvatureHalfWeight p v - curvatureLowerAlpha p v := by linarith
    have hcf0 : 0 ≤ curvatureHalfWeight p v - curvatureLowerAlpha p v := by linarith
    rw [max_eq_left (le_of_not_ge hc)]
    exact physical_selection_weaken hn hA hcf X Y (fun i => (hY i).le)
      (skewSupport_physical_fallback_lower hp hp3 hv0 hv1 hn hm hA hratio hcf0 X Y hX hY hXp hYp)

/-- The upper-branch fallback uses the same original lower coordinate and root selector. -/
theorem skewSupport_physical_selected_upper {p v n m A theta H0 alpha0 g0 m0 L y0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1/2 : ℝ) ≤ v) (hv1 : v < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v*n = theta*m)
    (hH0 : 0 < H0) (hH : H0 ≤ curvatureHalfWeight p v)
    (halpha : curvatureUpperAlpha p v ≤ alpha0)
    (hg0 : 0 < g0) (hg : g0 ≤ (p-1)/2) (hm0 : 0 < m0) (hL : 0 ≤ L)
    (hdisc : L^2 ≤ H0^2 - alpha0^2/(m0*g0^2)) (hy0 : 0 < y0) (hy1 : y0 ≤ 1)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, y0 ≤ Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i)^p) :
    ∃ f : ℝ, (A * max (H0-alpha0*(1/y0-1)) ((H0+L)/2) / n) *
      (∑ i, (Y i)^(p-2) * (n*(X i-Y i)-f*Y i)^2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have hYP (i : Fin 3) : 0 < Y i := hy0.trans_le (hY i)
  have ha : 0 ≤ curvatureUpperAlpha p v := by
    have h1 : 0 ≤ p-1 := by linarith
    have h2 : 0 ≤ p-2 := by linarith
    have h3 : 0 ≤ 2*v-1 := by linarith
    unfold curvatureUpperAlpha
    positivity
  obtain ⟨hkr, hkrH, hkrpoly⟩ := curvature_root_choice hH0 hg0 hm0 hL hdisc
  obtain ⟨hkH, hkpoly⟩ := curvature_guard_mono hkr hkrH hH ha halpha hg0 hg hm0 le_rfl hkrpoly
  by_cases hc : H0-alpha0*(1/y0-1) ≤ (H0+L)/2
  · rw [max_eq_right hc]
    exact skewSupport_physical_upper hp hp3 hv0 hv1 hn hm hA hratio hkr hkH hm0 hkpoly
      X Y hX hYP hXp hYp hmass
  · have hkr0 : 0 < (H0+L)/2 := hkr
    have hcut : 0 ≤ 1/y0-1 := sub_nonneg.mpr ((one_le_div hy0).mpr hy1)
    have hmul := mul_le_mul_of_nonneg_right halpha hcut
    have hcf : H0-alpha0*(1/y0-1) ≤
        curvatureHalfWeight p v - curvatureUpperAlpha p v*(1/y0-1) := by linarith
    have hcf0 : 0 ≤ curvatureHalfWeight p v - curvatureUpperAlpha p v*(1/y0-1) := by linarith
    rw [max_eq_left (le_of_not_ge hc)]
    exact physical_selection_weaken hn hA hcf X Y (fun i => (hYP i).le)
      (skewSupport_physical_fallback_upper hp hp3 hv0 hv1 hn hm hA hratio hy0 hcf0 X Y hX hY hXp hYp)

end HlawkaSchatten.AboveExponent
