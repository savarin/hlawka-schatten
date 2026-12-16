/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.QuadraticPayment
public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection

/-! Below-three physical projection with the exact discriminant and coordinate prices paid. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem projected_physical_lower_paid {p w n m A theta k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hw0 : (1 / 4 : ℝ) ≤ w) (hw1 : w ≤ 1 / 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : w * n = theta * m)
    (hk : 0 < k) (hm0 : 0 < m0)
    (hpoly : (curvatureLowerAlpha p w) ^ 2 ≤
      4 * k * (curvatureHalfWeight p w - k) * ((p - 1) / p) ^ 2 * m0)
    (c X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ Y i ^ p)
    (hprice : ∀ i, c i ≤ (A * k / n) * Y i ^ (p - 2)) :
    ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have hg : (p - 1) / p ≠ 0 := (div_pos (by linarith) (by linarith : 0 < p)).ne'
  have hkH := discriminant_halfWeight hk hg hm0 hpoly
  exact quadratic_projected_payment c (fun i => Y i ^ (p - 2)) X Y hprice
    (skewSupport_physical_lower hp hp3 hw0 hw1 hn hm hA hratio hk hkH hm0 hpoly
      X Y hX hY hXp hYp hmass)

theorem projected_physical_upper_paid {p w n m A theta k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hw0 : (1 / 2 : ℝ) ≤ w) (hw1 : w < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : w * n = theta * m)
    (hk : 0 < k) (hm0 : 0 < m0)
    (hpoly : (curvatureUpperAlpha p w) ^ 2 ≤
      4 * k * (curvatureHalfWeight p w - k) * ((p - 1) / 2) ^ 2 * m0)
    (c X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ Y i ^ p)
    (hprice : ∀ i, c i ≤ (A * k / n) * Y i ^ (p - 2)) :
    ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have hg : (p - 1) / 2 ≠ 0 := (div_pos (by linarith) (by norm_num : (0 : ℝ) < 2)).ne'
  have hkH := discriminant_halfWeight hk hg hm0 hpoly
  exact quadratic_projected_payment c (fun i => Y i ^ (p - 2)) X Y hprice
    (skewSupport_physical_upper hp hp3 hw0 hw1 hn hm hA hratio hk hkH hm0 hpoly
      X Y hX hY hXp hYp hmass)

end HlawkaSchatten.AboveExponent.Uniform
