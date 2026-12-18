/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AllExponents.BestConstant
public import HlawkaSchatten.DiagonalConstruction

/-!
# The sharp complex diagonal constant for every exponent at least one

The real cyclic bound now holds for every `p ≥ 1`: constant one up to `log 3 / log (3 / 2)`,
where the cyclic constant is one, and the above-exponent theorem beyond it. The circle averaging
of `DiagonalConstruction.ComplexTransfer` needs only `0 < p` apart from that real bound, so it is
repeated here with the new real bound. Sharpness and attainment use the existing cyclic lemmas for
`p > 1`; at `p = 1` the cyclic constant is one, attained at `t = 2`.
-/

@[expose] public section

namespace HlawkaSchatten.AllExponents

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory

/-- A Hlawka constant on `Fin (card ι)` coordinates holds on `ι` coordinates. -/
theorem hasHlawkaConstant_of_fin_card {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {p C : ℝ}
    (hC : HasHlawkaConstant (lpNorm p : (Fin (Fintype.card ι) → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  intro x y z
  have h := hC (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The real cyclic bound for every `p ≥ 1` in every dimension. -/
theorem real_cyclic_hlawka_fin {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    HasHlawkaConstant (lpNorm p : (Fin m → ℝ) → ℝ) (cyclicConstant p) := by
  by_cases hW : p ≤ Real.log 3 / Real.log (3 / 2)
  · rw [cyclicConstant_eq_one_of_le_pW p hp hW]
    exact hlawka_one_le_of_le_pW p hp hW m
  · exact AboveExponent.FullRange.cyclic_hlawka (le_of_lt (not_le.mp hW)) m

/-- The real cyclic bound for every `p ≥ 1` on every finite index type. -/
theorem real_cyclic_hlawka {p : ℝ} (hp : 1 ≤ p) {ι : Type*} [Fintype ι] :
    HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) (cyclicConstant p) :=
  hasHlawkaConstant_of_fin_card (real_cyclic_hlawka_fin hp _)

variable {ι : Type*} [Fintype ι]

/-- `powerDeficit_nonneg_on_projection_hull` with `256 ≤ p` weakened to `1 ≤ p`. -/
theorem powerDeficit_nonneg_on_projection_hull_of_one_le {p : ℝ} (hp : 1 ≤ p) (x y z : ι → ℂ) :
    convexHull ℝ (Set.range (sevenProjections p x y z)) ⊆
      {a | 0 ≤ powerDeficit p (cyclicConstant p) a} := by
  classical
  intro a ha
  have hp0 : 0 < p := by linarith
  obtain ⟨κ, _, w, points, hw, _, hpoints, hsum⟩ := mem_convexHull_iff_exists_fintype.mp ha
  choose u hu using hpoints
  have hsum' : ∑ k, w k • sevenProjections p x y z (u k) = a := by
    simpa only [hu] using hsum
  let R : (ι → ℂ) → κ × ι → ℝ := finiteProjection p w u
  have hadd (v v' : ι → ℂ) : R (v + v') = R v + R v' := finiteProjection_add p w u v v'
  have hn (k : Fin 7) : lpNorm p (R (sevenVectors x y z k)) = (a k) ^ (1 / p) := by
    rw [lpNorm_finiteProjection hp0 w u hw]
    congr 1
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sevenProjections] using
      congrFun hsum' k
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  have h5 := hn 5
  have h6 := hn 6
  change lpNorm p (R x) = (a 0) ^ (1 / p) at h0
  change lpNorm p (R y) = (a 1) ^ (1 / p) at h1
  change lpNorm p (R z) = (a 2) ^ (1 / p) at h2
  change lpNorm p (R (x + y)) = (a 3) ^ (1 / p) at h3
  change lpNorm p (R (x + z)) = (a 4) ^ (1 / p) at h4
  change lpNorm p (R (y + z)) = (a 5) ^ (1 / p) at h5
  change lpNorm p (R (x + y + z)) = (a 6) ^ (1 / p) at h6
  have h := real_cyclic_hlawka hp (R x) (R y) (R z)
  simp only [tripleGap, pairGapSum, pairGap, ← hadd] at h
  change 0 ≤ powerDeficit p (cyclicConstant p) a
  unfold powerDeficit
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  nlinarith

/-- `complex_hlawka_bound` with `256 ≤ p` weakened to `1 ≤ p`. -/
theorem complex_hlawka_bound_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    HasHlawkaConstant (lpNorm p : (ι → ℂ) → ℝ) (cyclicConstant p) := by
  intro x y z
  have hp0 : 0 < p := by linarith
  let F := sevenProjections p x y z
  let m : Fin 7 → ℝ := ∫ u : Circle, F u ∂circleMeasure
  have hcont : Continuous F := continuous_sevenProjections hp0 x y z
  have hfi : Integrable F circleMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : m ∈ closure (convexHull ℝ (Set.range F)) := by
    apply (convex_convexHull ℝ (Set.range F)).closure.integral_mem isClosed_closure _ hfi
    exact Filter.Eventually.of_forall fun u ↦
      subset_closure (subset_convexHull ℝ (Set.range F) (Set.mem_range_self u))
  have hclosed : IsClosed {a | 0 ≤ powerDeficit p (cyclicConstant p) a} :=
    isClosed_le continuous_const (continuous_powerDeficit hp0 _)
  have hnon : 0 ≤ powerDeficit p (cyclicConstant p) m :=
    (closure_minimal (powerDeficit_nonneg_on_projection_hull_of_one_le hp x y z) hclosed) hm
  have hcoord (k : Fin 7) : m k = circleMoment p * ∑ i, ‖sevenVectors x y z k i‖ ^ p := by
    calc
      _ = ∫ u : Circle, F u k ∂circleMeasure :=
        ((ContinuousLinearMap.proj k : (Fin 7 → ℝ) →L[ℝ] ℝ).integral_comp_comm hfi).symm
      _ = _ := integral_projectionPower hp0 (sevenVectors x y z k)
  let c := circleMoment p ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos (circleMoment_pos hp0) _
  have hroot (k : Fin 7) : (m k) ^ (1 / p) = c * lpNorm p (sevenVectors x y z k) := by
    rw [hcoord, Real.mul_rpow (circleMoment_pos hp0).le
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    rfl
  simp only [powerDeficit, hroot] at hnon
  change 0 ≤ (2 * cyclicConstant p - 1) *
      (c * lpNorm p x + c * lpNorm p y + c * lpNorm p z) + c * lpNorm p (x + y + z) -
    cyclicConstant p * (c * lpNorm p (x + y) + c * lpNorm p (x + z) + c * lpNorm p (y + z)) at hnon
  have hscaled : 0 ≤ c * (cyclicConstant p * pairGapSum (lpNorm p) x y z -
      tripleGap (lpNorm p) x y z) := by
    convert hnon using 1
    unfold pairGapSum pairGap tripleGap
    ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hc).mp hscaled)

end HlawkaSchatten.AllExponents

namespace HlawkaSchatten.DiagonalConstruction

/-- The Schatten norm of the operator with diagonal `d`. -/
noncomputable def diagonalSchattenNorm {n : ℕ} (p : ℝ) (d : Fin n → ℂ) : ℝ :=
  let T := Matrix.toEuclideanLin (Matrix.diagonal d)
  (∑ i ∈ T.singularValues.support, (T.singularValues i) ^ p) ^ (1 / p)

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.AllExponents

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory

theorem diagonalSchattenNorm_eq_lpNorm {p : ℝ} (hp : 0 < p) (n : ℕ) :
    diagonalSchattenNorm (n := n) p = (DiagonalConstruction.lpNorm p : (Fin n → ℂ) → ℝ) :=
  funext fun d => schattenPNorm_diagonal hp d

/-- `diagonal_hlawka_bound` of the construction Challenge, with `256 ≤ p` weakened to `1 ≤ p`. -/
theorem diagonal_hlawka_bound :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ,
      HasHlawkaConstant (diagonalSchattenNorm (n := n) p) (cyclicConstant p) := by
  intro p hp n
  rw [diagonalSchattenNorm_eq_lpNorm (by linarith) n]
  exact complex_hlawka_bound_of_one_le hp

/-- `diagonal_hlawka_sharp` of the construction Challenge, with `256 ≤ p` weakened to `1 ≤ p`. -/
theorem diagonal_hlawka_sharp :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n → ∀ C : ℝ,
      HasHlawkaConstant (diagonalSchattenNorm (n := n) p) C → cyclicConstant p ≤ C := by
  intro p hp n hn C hC
  rw [diagonalSchattenNorm_eq_lpNorm (by linarith) n] at hC
  rcases hp.eq_or_lt with rfl | hp1
  · rw [cyclicConstant_one]
    exact AboveExponent.one_le_of_real_constant one_pos hn (real_constant_of_complex_constant hC)
  · exact DiagonalConstruction.cyclicConstant_le_of_complex_constant hp1 hn hC

/-- `cyclic_maximum_attained` of the construction Challenge, with `256 ≤ p` weakened to `1 ≤ p`. -/
theorem cyclic_maximum_attained :
    ∀ p : ℝ, 1 ≤ p →
      ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  intro p hp
  rcases hp.eq_or_lt with rfl | hp1
  · exact ⟨2, by norm_num, by rw [cyclicRatio_two, cyclicConstant_one]⟩
  · exact DiagonalConstruction.cyclic_maximum_attained hp1

end HlawkaSchatten.AllExponents
