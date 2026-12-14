/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.Projection
public import Mathlib.Tactic.FieldSimp

/-!
# A common curvature bound from length endpoints

Endpoint projection shifts need not agree. A single positive weighted
quadratic minimum supplies the required physical shift at every length.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry Set

private theorem endpoint_quadratic_minimum (c X Y : Fin 3 → ℝ)
    (hc : ∀ i, 0 < c i) (hY : Y ≠ 0) :
    ∃ a : ℝ, ∀ t : ℝ, (∑ i, c i * (X i - a * Y i) ^ 2) ≤
      ∑ i, c i * (X i - t * Y i) ^ 2 := by
  let A : ℝ := ∑ i, c i * (X i) ^ 2
  let B : ℝ := ∑ i, c i * X i * Y i
  let D : ℝ := ∑ i, c i * (Y i) ^ 2
  have hnonzero : ∃ i : Fin 3, Y i ≠ 0 := by
    by_contra! hn
    apply hY
    ext i
    exact hn i
  obtain ⟨i, hi⟩ := hnonzero
  have hD : 0 < D := by
    apply lt_of_lt_of_le (mul_pos (hc i) (sq_pos_of_ne_zero hi))
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hc j).le (sq_nonneg _))
      (Finset.mem_univ i)
  have hpoly (t : ℝ) : (∑ i, c i * (X i - t * Y i) ^ 2) = A - 2 * t * B + t ^ 2 * D := by
    calc
      _ = ∑ i, (c i * (X i) ^ 2 - 2 * t * (c i * X i * Y i) +
          t ^ 2 * (c i * (Y i) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j _hj
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨B / D, fun t => ?_⟩
  rw [hpoly, hpoly]
  have hsq := mul_nonneg hD.le (sq_nonneg (t - B / D))
  have heq : A - 2 * t * B + t ^ 2 * D -
      (A - 2 * (B / D) * B + (B / D) ^ 2 * D) = D * (t - B / D) ^ 2 := by
    field_simp [hD.ne']
    <;> ring
  exact sub_nonneg.mp (heq.symm ▸ hsq)

theorem weightedProjection_endpoint_transfer
    (c X Y : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (hY : Y ≠ 0)
    {N n L R : ℝ} (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1)
    (hleft : ∃ t : ℝ, N ^ 2 * (∑ i, c i * (X i - t * Y i) ^ 2) ≤ N * L - R)
    (hright : ∃ t : ℝ, (∑ i, c i * (X i - t * Y i) ^ 2) ≤ L - R) :
    ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤ n * L - R := by
  obtain ⟨a, ha⟩ := endpoint_quadratic_minimum c X Y hc hY
  let q : ℝ := ∑ i, c i * (X i - a * Y i) ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
  obtain ⟨l, hl⟩ := hleft
  obtain ⟨r, hr⟩ := hright
  have hleftq : N ^ 2 * q ≤ N * L - R :=
    le_trans (mul_le_mul_of_nonneg_left (ha l) (sq_nonneg N)) hl
  have hrightq : q ≤ L - R := le_trans (ha r) hr
  have hpaid : n ^ 2 * q ≤ n * L - R := by
    by_cases hN1 : N = 1
    · have hn : n = 1 := le_antisymm hn1 (by simpa only [hN1] using hNn)
      simpa only [hn, one_pow, one_mul] using hrightq
    · have hNN : N < 1 := lt_of_le_of_ne (le_trans hNn hn1) hN1
      have h0 := mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hleftq)
      have h1 := mul_nonneg (sub_nonneg.mpr hNn) (sub_nonneg.mpr hrightq)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hNN.le))
        (sub_nonneg.mpr hNn)) (sub_nonneg.mpr hn1)
      have hh : 0 ≤ (1 - N) * (n * L - R - n ^ 2 * q) := by
        have heq : (1 - N) * (n * L - R - n ^ 2 * q) =
            (1 - n) * (N * L - R - N ^ 2 * q) +
            (n - N) * (L - R - q) + q * (1 - N) * (n - N) * (1 - n) := by ring
        rw [heq]
        exact add_nonneg (add_nonneg h0 h1) h2
      by_contra hn
      have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hNN) (sub_neg.mpr (lt_of_not_ge hn))
      linarith only [hh, hneg]
  refine ⟨n * (a - 1), ?_⟩
  calc
    _ = ∑ i, n ^ 2 * (c i * (X i - a * Y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = n ^ 2 * q := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := hpaid

end HlawkaSchatten.AboveExponent
