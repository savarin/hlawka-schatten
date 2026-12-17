/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.StableLaw
public import HlawkaSchatten.BelowExponent.Euclidean
public import HlawkaSchatten.AboveExponent.Foundation.CriticalExponent
public import HlawkaSchatten.AboveExponent.Optimality.LowerBounds

/-!
# Constant one from `p = 1` to the critical exponent, given the critical endpoint

The `ℓ₁` endpoint is a coordinatewise sum of Hlawka inequalities for the norm of the
coordinates; for real and complex coordinates that norm is Euclidean. Between `1` and
`log 3 / log (3 / 2)` the stable-law transfer moves the critical endpoint down. The cyclic
constant is then exactly one on the whole closed interval, at `p = 1` by direct computation.
Finally, assuming two public complex theorems, the complex least constant is the cyclic
constant for every `p ≥ 1`. Here the critical endpoint is a hypothesis `hW`, so this file
needs neither the critical certificates nor the above-exponent proof.
-/

@[expose] public section

namespace HlawkaSchatten.AllExponents

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.BelowExponent

/-- The `ℓ₁` coordinate norm is the sum of the coordinate norms. -/
theorem lpNorm_one_eq_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (x : ι → E) :
    lpNorm 1 x = ∑ i, ‖x i‖ := by
  simp [lpNorm]

/-- Constant-one Hlawka for the coordinate norm passes to the `ℓ₁` sum. -/
theorem hlawka_lpNorm_one {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (hE : HasHlawkaConstant (fun x : E => ‖x‖) 1) :
    HasHlawkaConstant (lpNorm 1 : (ι → E) → ℝ) 1 := by
  apply (hasHlawkaConstant_one_iff _).2
  intro x y z
  have h := (hasHlawkaConstant_one_iff _).1 hE
  simp only [lpNorm_one_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h (x i) (y i) (z i)

/-- Real `ℓ₁` in every dimension. -/
theorem hlawka_one_real (n : ℕ) : HasHlawkaConstant (lpNorm 1 : (Fin n → ℝ) → ℝ) 1 :=
  hlawka_lpNorm_one (hilbert_hlawka ℝ)

/-- Complex `ℓ₁` in every dimension: a sum of Euclidean planes. -/
theorem hlawka_one_complex (n : ℕ) : HasHlawkaConstant (lpNorm 1 : (Fin n → ℂ) → ℝ) 1 :=
  hlawka_lpNorm_one (hilbert_hlawka ℂ)

theorem two_lt_pW : (2 : ℝ) < Real.log 3 / Real.log (3 / 2) :=
  AboveExponent.two_lt_criticalExponent

/-- Target 1, given the critical endpoint `hW`: real constant-one Hlawka for
`1 ≤ p ≤ log 3 / log (3 / 2)`, every dimension. -/
theorem hlawka_one_le_of_le_pW_of_critical
    (hW : ∀ n : ℕ,
      HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1) :
    ∀ p : ℝ, 1 ≤ p → p ≤ Real.log 3 / Real.log (3 / 2) → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1 := by
  intro p hp hpW n
  rcases hp.eq_or_lt with rfl | hp1
  · exact hlawka_one_real n
  rcases hpW.lt_or_eq with hlt | rfl
  · exact hlawka_of_diagonalMean (diagonalMean_exists hp1 hlt n) (hW n)
  · exact hW n

/-- At `p = 1` every cyclic ratio on `[1/2, 2]` is at most one (it is `1/2` or `t/2`). -/
theorem cyclicRatio_one_le {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    cyclicRatio 1 t ≤ 1 := by
  obtain ⟨h1, h2⟩ := ht
  have hA : cyclicA 1 t = t + 2 := by simp [cyclicA]
  have hB : cyclicB 1 t = 2 * |1 - t| + 2 := by simp [cyclicB]
  have h3 : (3 : ℝ) ^ (1 / (1 : ℝ)) = 3 := by norm_num
  rw [cyclicRatio, hA, hB, h3, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - t)]
  rcases le_total t 1 with h | h
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), div_le_one (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith : 1 - t ≤ 0), div_le_one (by linarith)]
    linarith

/-- The cyclic constant at `p = 1` is one, attained at `t = 2`. -/
theorem cyclicConstant_one : cyclicConstant 1 = 1 := by
  have hle : ∀ r ∈ cyclicRatio 1 '' Set.Icc (1 / 2 : ℝ) 2, r ≤ 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact cyclicRatio_one_le ht
  have hmem : (1 : ℝ) ∈ cyclicRatio 1 '' Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨2, by norm_num, cyclicRatio_two 1⟩
  unfold cyclicConstant
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hle) (le_csSup ⟨1, hle⟩ hmem)

/-- Target 2, given the critical endpoint `hW`: the cyclic constant is one for
`1 ≤ p ≤ log 3 / log (3 / 2)`. -/
theorem cyclicConstant_eq_one_of_le_pW_of_critical
    (hW : ∀ n : ℕ,
      HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1) :
    ∀ p : ℝ, 1 ≤ p → p ≤ Real.log 3 / Real.log (3 / 2) → cyclicConstant p = 1 := by
  intro p hp hpW
  rcases hp.eq_or_lt with rfl | hp1
  · exact cyclicConstant_one
  · exact le_antisymm
      (AboveExponent.cyclicConstant_le_of_real_constant hp1 (n := 3) le_rfl
        (hlawka_one_le_of_le_pW_of_critical hW p hp hpW 3))
      (one_le_cyclicConstant hp1)

/-- Target 4, given the critical endpoint `hW`: the complex least constant is the cyclic
constant for every `p ≥ 1`, given the public complex theorem for `p ≥ 2` (`H2`) and the
public real-to-complex transfer (`HR`). -/
theorem complex_isLeast_of_public_of_critical
    (hW : ∀ n : ℕ,
      HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1)
    (H2 : ∀ p : ℝ, 2 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p))
    (HR : ∀ p : ℝ, 1 < p → HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) →
      IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p)) :
    ∀ p : ℝ, 1 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  rcases le_or_gt 2 p with h2 | h2
  · exact H2 p h2
  have hpW : p ≤ Real.log 3 / Real.log (3 / 2) := by linarith [two_lt_pW]
  rcases hp.eq_or_lt with rfl | hp1
  · rw [cyclicConstant_one]
    refine ⟨fun n => hlawka_one_complex n, fun C hC => ?_⟩
    exact AboveExponent.one_le_of_real_constant one_pos (n := 3) le_rfl
      (real_constant_of_complex_constant (hC 3))
  · apply HR p hp1
    rw [cyclicConstant_eq_one_of_le_pW_of_critical hW p hp hpW]
    exact hlawka_one_le_of_le_pW_of_critical hW p hp hpW 3

end HlawkaSchatten.AllExponents
