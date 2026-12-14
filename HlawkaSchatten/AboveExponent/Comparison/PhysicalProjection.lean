/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.NormalizedProjection
public import HlawkaSchatten.AboveExponent.Comparison.EndpointTransfer

/-!
# Projected curvature for physical norm support costs

The unit-vector estimates retain their exact length factor and become
bounds for physical errors. The reference input scale enters only through v.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

private theorem physical_unit_norm {p : ℝ} (X : Fin 3 → ℝ) (hXp : powerSum p X = 1) :
    lpNorm p X = 1 := by
  change powerSum p X ^ (1 / p) = 1
  rw [hXp, Real.one_rpow]

theorem normSupportDefect_of_unit_smul {p n m : ℝ} (hp : 2 < p)
    (hn : 0 < n) (hm : 0 < m) (X Y : Fin 3 → ℝ)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1) :
    normSupportDefect p (n • X) (m • Y) = n * (1 - powerPair p Y X) := by
  have hX1 := physical_unit_norm X hXp
  have hY1 := physical_unit_norm Y hYp
  have hnx : lpNorm p (n • X) = n := by
    rw [lpNorm_smul (by linarith : 0 < p), hX1, abs_of_pos hn, mul_one]
  have hmy : lpNorm p (m • Y) = m := by
    rw [lpNorm_smul (by linarith : 0 < p), hY1, abs_of_pos hm, mul_one]
  rw [normSupportDefect_eq_normalized hp (n • X) (m • Y)
    (by rw [hnx]; exact hn) (by rw [hmy]; exact hm), hnx, hmy]
  have hXeq : (fun i => (n • X) i / n) = X := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ (X i) hn.ne'
  have hYeq : (fun i => (m • Y) i / m) = Y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ (Y i) hm.ne'
  rw [hXeq, hYeq]

private theorem physical_projected_lift {p v n m A theta k : ℝ}
    (hp : 2 < p) (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A)
    (hratio : v * n = theta * m) (X Y : Fin 3 → ℝ)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hbound : k * (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) ≤
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y)) :
    ∃ f : ℝ, (A * k / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  refine ⟨n * (powerPair p Y X - 1), ?_⟩
  have he : (∑ i, (Y i) ^ (p - 2) *
      (n * (X i - Y i) - n * (powerPair p Y X - 1) * Y i) ^ 2) =
      n ^ 2 * (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [he]
  calc
    _ = A * n * (k * (∑ i, (Y i) ^ (p - 2) *
        (X i - powerPair p Y X * Y i) ^ 2)) := by
      field_simp [hn.ne']
      <;> ring
    _ ≤ A * n * ((1 - powerPair p Y X) - v * (1 - powerPair p X Y)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hA hn.le)
    _ = _ := by
      rw [normSupportDefect_of_unit_smul hp hn hm X Y hXp hYp,
        normSupportDefect_of_unit_smul hp hm hn Y X hYp hXp]
      have hscale := congrArg (fun t : ℝ => A * t * (1 - powerPair p X Y)) hratio
      nlinarith only [hscale]

theorem skewSupport_physical_lower {p v n m A theta k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureLowerAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / p) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p)
    : ∃ f : ℝ,
      (A * k / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_variance_lower hp hp3 hv0 hv1 hk hkH hm0 hpoly X Y hX hY hXp hYp hmass

theorem skewSupport_physical_upper {p v n m A theta k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureUpperAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / 2) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p)
    : ∃ f : ℝ,
      (A * k / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_variance_upper hp hp3 hv0 hv1 hk hkH hm0 hpoly X Y hX hY hXp hYp hmass

theorem skewSupport_physical_fallback_lower {p v n m A theta : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hk : 0 ≤ (curvatureHalfWeight p v - curvatureLowerAlpha p v))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    : ∃ f : ℝ,
      (A * (curvatureHalfWeight p v - curvatureLowerAlpha p v) / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_fallback_lower hp hp3 hv0 hv1 hk X Y hX hY hXp hYp

theorem skewSupport_physical_fallback_upper {p v n m A theta y0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hy0 : 0 < y0)
    (hk : 0 ≤ (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1)))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, y0 ≤ Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    : ∃ f : ℝ,
      (A * (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1)) / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_fallback_upper hp hp3 hv0 hv1 hy0 hk X Y hX hY hXp hYp

end HlawkaSchatten.AboveExponent
