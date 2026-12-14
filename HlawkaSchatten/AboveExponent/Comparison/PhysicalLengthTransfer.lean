/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection

/-! # The two physical input endpoints pay every actual intermediate own length -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem physical_curvature_length_transfer {p N n m A theta : ℝ}
    (hp : 2 < p) (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1) (hm : 0 < m)
    (c X Y : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hleft : ∃ f : ℝ, (∑ i, c i*(N*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p (N • X) (m • Y)-theta*normSupportDefect p (m • Y) (N • X)))
    (hright : ∃ f : ℝ, (∑ i, c i*(1*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p ((1 : ℝ) • X) (m • Y)-theta*normSupportDefect p (m • Y) ((1 : ℝ) • X))) :
    ∃ f : ℝ, (∑ i, c i*(n*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p (n • X) (m • Y)-theta*normSupportDefect p (m • Y) (n • X)) := by
  let L := A*(1-powerPair p Y X)
  let R := A*theta*m*(1-powerPair p X Y)
  have hYn : Y ≠ 0 := by
    intro he
    have hzero : Y 0 = 0 := congrFun he 0
    linarith only [hY 0, hzero]
  have hl : ∃ t : ℝ, N^2*(∑ i, c i*(X i-t*Y i)^2) ≤ N*L-R := by
    obtain ⟨f, hf⟩ := hleft
    refine ⟨1+f/N, ?_⟩
    have he : N^2*(∑ i, c i*(X i-(1+f/N)*Y i)^2) =
        ∑ i, c i*(N*(X i-Y i)-f*Y i)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      field_simp [hN.ne']
      <;> ring
    rw [he]
    convert hf using 1
    rw [normSupportDefect_of_unit_smul hp hN hm X Y hXp hYp,
      normSupportDefect_of_unit_smul hp hm hN Y X hYp hXp]
    dsimp only [L, R]
    ring
  have hr : ∃ t : ℝ, (∑ i, c i*(X i-t*Y i)^2) ≤ L-R := by
    obtain ⟨f, hf⟩ := hright
    refine ⟨1+f, ?_⟩
    have he : (∑ i, c i*(X i-(1+f)*Y i)^2) =
        ∑ i, c i*(1*(X i-Y i)-f*Y i)^2 := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [he]
    convert hf using 1
    rw [normSupportDefect_of_unit_smul hp (by norm_num : (0 : ℝ) < 1) hm X Y hXp hYp,
      normSupportDefect_of_unit_smul hp hm (by norm_num : (0 : ℝ) < 1) Y X hYp hXp]
    dsimp only [L, R]
    ring
  obtain ⟨f, hf⟩ := weightedProjection_endpoint_transfer c X Y hc hYn hN hNn hn1 hl hr
  refine ⟨f, hf.trans_eq ?_⟩
  have hn : 0 < n := hN.trans_le hNn
  rw [normSupportDefect_of_unit_smul hp hn hm X Y hXp hYp,
    normSupportDefect_of_unit_smul hp hm hn Y X hYp hXp]
  dsimp only [L, R]
  ring

end HlawkaSchatten.AboveExponent
