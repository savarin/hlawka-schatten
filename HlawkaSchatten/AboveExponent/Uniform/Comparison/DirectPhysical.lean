/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection
public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport

/-! Two coordinate curvature payments lift to one physical bound at every intervening length. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

private theorem direct_coordinate_endpoint {p n A v : ℝ}
    (hp : 2 < p) (hn : 0 < n) (c X Y : Fin 3 → ℝ)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hpoint : ∀ i, n * c i ≤ A * skewPowerRemainder p (v / n) (X i) (Y i)) :
    n ^ 2 * (∑ i, c i * (X i - Y i) ^ 2) ≤
      n * (A * (1 - powerPair p Y X)) - A * v * (1 - powerPair p X Y) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _hi => mul_le_mul_of_nonneg_right (hpoint i) (sq_nonneg (X i - Y i)))
  simp_rw [mul_assoc] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_skewPowerRemainder_eq_unitDefects hp (v / n) X Y hXp hYp] at h
  have hm := mul_le_mul_of_nonneg_left h hn.le
  convert hm using 1 <;> field_simp [hn.ne'] <;> ring

/-- The finite endpoint comparisons are explicit debts, and are never inferred from an old graph pass. -/
theorem direct_physical_of_endpoints {p N n m A v theta : ℝ}
    (hp : 2 < p) (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1) (hm : 0 < m)
    (hratio : theta * m = v) (c X Y : Fin 3 → ℝ)
    (hc : ∀ i, 0 < c i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hleft : ∀ i, N * c i ≤ A * skewPowerRemainder p (v / N) (X i) (Y i))
    (hright : ∀ i, c i ≤ A * skewPowerRemainder p v (X i) (Y i)) :
    ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  let L : ℝ := A * (1 - powerPair p Y X)
  let R : ℝ := A * v * (1 - powerPair p X Y)
  have hYne : Y ≠ 0 := by
    intro hz
    have he : powerSum p Y = 0 := by
      rw [hz]
      simp [powerSum, Real.zero_rpow (ne_of_gt (by linarith : 0 < p))]
    linarith only [hYp, he]
  have he := weightedProjection_endpoint_transfer c X Y hc hYne hN hNn hn1
    (L := L) (R := R)
    (by
      refine ⟨1, ?_⟩
      simpa only [one_mul] using direct_coordinate_endpoint hp hN c X Y hXp hYp hleft)
    (by
      refine ⟨1, ?_⟩
      have h := direct_coordinate_endpoint hp (by norm_num : (0 : ℝ) < 1) c X Y hXp hYp
        (by simpa only [one_mul, div_one] using hright)
      simpa only [one_pow, one_mul] using h)
  have hn : 0 < n := hN.trans_le hNn
  have hcost : n * L - R = A * (normSupportDefect p (n • X) (m • Y) -
      theta * normSupportDefect p (m • Y) (n • X)) := by
    rw [normSupportDefect_of_unit_smul hp hn hm X Y hXp hYp,
      normSupportDefect_of_unit_smul hp hm hn Y X hYp hXp]
    rw [← mul_assoc theta m _, hratio]
    dsimp only [L, R]
    ring
  rw [hcost] at he
  exact he

end HlawkaSchatten.AboveExponent.Uniform
