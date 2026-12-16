/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection
public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport

/-! Physical projection payments, composed from independently shifted length endpoints. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

def uniformPhysicalPayment (p A theta m n : ℝ) (c X Y : Fin 3 → ℝ) : Prop :=
  ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤
    A * (normSupportDefect p (n • X) (m • Y) - theta * normSupportDefect p (m • Y) (n • X))

theorem weighted_shift_normalize (c X Y : Fin 3 → ℝ) {n : ℝ} (hn : 0 < n) (f : ℝ) :
    n ^ 2 * (∑ i, c i * (X i - (1 + f / n) * Y i) ^ 2) =
      ∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  field_simp [hn.ne']
  <;> ring

theorem physical_payment_of_endpoints {p N n m A v theta : ℝ}
    (hp : 2 < p) (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1) (hm : 0 < m)
    (hratio : theta * m = v) (c X Y : Fin 3 → ℝ) (hc : ∀ i, 0 < c i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hleft : uniformPhysicalPayment p A theta m N c X Y)
    (hright : uniformPhysicalPayment p A theta m 1 c X Y) :
    uniformPhysicalPayment p A theta m n c X Y := by
  let L : ℝ := A * (1 - powerPair p Y X)
  let R : ℝ := A * v * (1 - powerPair p X Y)
  have hcost (t : ℝ) (ht : 0 < t) :
      A * (normSupportDefect p (t • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (t • X)) = t * L - R := by
    rw [normSupportDefect_of_unit_smul hp ht hm X Y hXp hYp,
      normSupportDefect_of_unit_smul hp hm ht Y X hYp hXp]
    rw [← mul_assoc theta m _, hratio]
    dsimp only [L, R]
    ring
  have hYne : Y ≠ 0 := by
    intro hz
    have he : powerSum p Y = 0 := by
      rw [hz]
      simp [powerSum, Real.zero_rpow (ne_of_gt (by linarith only [hp] : 0 < p))]
    linarith only [hYp, he]
  obtain ⟨fl, hfl⟩ := hleft
  obtain ⟨fr, hfr⟩ := hright
  have hl : ∃ t : ℝ, N ^ 2 * (∑ i, c i * (X i - t * Y i) ^ 2) ≤ N * L - R := by
    refine ⟨1 + fl / N, ?_⟩
    rw [weighted_shift_normalize c X Y hN, ← hcost N hN]
    exact hfl
  have hr : ∃ t : ℝ, (∑ i, c i * (X i - t * Y i) ^ 2) ≤ L - R := by
    refine ⟨1 + fr / 1, ?_⟩
    have he := weighted_shift_normalize c X Y (by norm_num : (0 : ℝ) < 1) fr
    simp only [one_pow, one_mul] at he hfr
    rw [he]
    have h := hcost 1 (by norm_num)
    simp only [one_mul] at h
    rw [← h]
    exact hfr
  have h := weightedProjection_endpoint_transfer c X Y hc hYne hN hNn hn1 hl hr
  rw [← hcost n (hN.trans_le hNn)] at h
  exact h

end HlawkaSchatten.AboveExponent.Uniform
