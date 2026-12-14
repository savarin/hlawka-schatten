/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainSupportCoefficients

/-!
# Original fixed-theta affine support

Only the common primal coefficients are combined across vertices.
The mixing vector stays fixed and no independent row profile is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original supported coefficients are affine in lengths and extra weight at one fixed theta. -/
theorem mainSupportCoefficient_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ) (theta : Fin 3 → ℝ)
    (hw : (∑ v, w v) = 1) (j : Fin 4) (i : Fin 3) :
    mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v) j i =
      ∑ v, w v * mainSupportCoefficient (n v) theta (u v) j i := by
  fin_cases j
  · change theta i = ∑ v, w v * theta i
    rw [← Finset.sum_mul, hw, one_mul]
  · change (∑ v, w v * n v 0) * (if i = 0 then theta i else 1 - theta i) =
      ∑ v, w v * (n v 0 * (if i = 0 then theta i else 1 - theta i))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · change (∑ v, w v * n v 1) * (if i = 1 then theta i else 1 - theta i) =
      ∑ v, w v * (n v 1 * (if i = 1 then theta i else 1 - theta i))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · change (∑ v, w v * n v 2) * (if i = 2 then theta i else 1 - theta i) +
      (∑ v, w v * u v) =
        ∑ v, w v * (n v 2 * (if i = 2 then theta i else 1 - theta i) + u v)
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring

/-- Finite weighted dot products preserve exactly the SAME fixed feature vector. -/
theorem weighted_feature_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (f : ι → κ → ℝ) (g : κ → ℝ) :
    (∑ k, (∑ v, w v * f v k) * g k) = ∑ v, w v * (∑ k, f v k * g k) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

noncomputable def mainFeatureValue (C F : Fin 4 → Fin 3 → ℝ) (e B : Fin 4 → ℝ) : ℝ :=
  (∑ k : Fin 4 × Fin 3, C k.1 k.2 * F k.1 k.2) + ∑ j : Fin 4, e j * B j

/-- Common primal scores are linear in coefficients and bonuses on one SAME feature array. -/
theorem mainFeatureValue_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (C : ι → Fin 4 → Fin 3 → ℝ) (e : ι → Fin 4 → ℝ)
    (F : Fin 4 → Fin 3 → ℝ) (B : Fin 4 → ℝ) :
    mainFeatureValue (fun j i => ∑ v, w v * C v j i) F (fun j => ∑ v, w v * e v j) B =
      ∑ v, w v * mainFeatureValue (C v) F (e v) B := by
  have hc := weighted_feature_dot w (fun v (k : Fin 4 × Fin 3) => C v k.1 k.2)
    (fun k => F k.1 k.2)
  have he := weighted_feature_dot w e B
  unfold mainFeatureValue
  rw [hc, he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The original fixed-theta vertex combination is a common primal identity, not a dual interpolation. -/
theorem mainFeatureValue_coefficients_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ) (theta : Fin 3 → ℝ)
    (e : ι → Fin 4 → ℝ) (F : Fin 4 → Fin 3 → ℝ) (B : Fin 4 → ℝ)
    (hw : (∑ v, w v) = 1) :
    mainFeatureValue
      (mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v))
      F (fun j => ∑ v, w v * e v j) B =
        ∑ v, w v * mainFeatureValue (mainSupportCoefficient (n v) theta (u v)) F (e v) B := by
  have hc : mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v) =
      fun j i => ∑ v, w v * mainSupportCoefficient (n v) theta (u v) j i := by
    funext j i
    exact mainSupportCoefficient_mix w n u theta hw j i
  rw [hc]
  exact mainFeatureValue_mix w (fun v => mainSupportCoefficient (n v) theta (u v)) e F B

end HlawkaSchatten.AboveExponent
