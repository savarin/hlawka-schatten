/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The original long T-column endpoint alternative

The derivative changes sign from positive to negative, because the
ratio t/(P+a*t) increases. The closed zero endpoint is retained.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original T expression is bounded below by one of its two actual interval endpoints. -/
theorem corner_t_endpoint_alternative {s P a k T t : ℝ}
    (hs : 1 < s) (hP : 0 < P) (ha : 0 < a) (hk : 0 ≤ k)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    k * P ^ s ≤ k * (P + a * t) ^ s - t ^ s ∨
      k * (P + a * T) ^ s - T ^ s ≤ k * (P + a * t) ^ s - t ^ s := by
  let f := fun x : ℝ => k * (P + a * x) ^ s - x ^ s
  let v := fun x : ℝ => (x / (P + a * x)) ^ (s - 1)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hden (x : ℝ) (hx : 0 ≤ x) : 0 < P + a * x :=
    add_pos_of_pos_of_nonneg hP (mul_nonneg ha.le hx)
  have hd (x : ℝ) : HasDerivAt f
      (s * (k * a * (P + a * x) ^ (s - 1) - x ^ (s - 1))) x := by
    have h1 := (((hasDerivAt_const x P).add ((hasDerivAt_id x).const_mul a)).rpow_const
      (Or.inr hs.le)).const_mul k
    simp only [Pi.add_apply, id_eq] at h1
    have h2 := Real.hasDerivAt_rpow_const (x := x) (Or.inr hs.le)
    convert! h1.sub h2 using 1 <;> (try dsimp only [f]) <;> ring
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hmono : MonotoneOn v (Set.Ici 0) := by
    intro x hx y hy hxy
    apply Real.rpow_le_rpow
    · exact div_nonneg hx (hden x hx).le
    · apply (div_le_div_iff₀ (hden x hx) (hden y hy)).mpr
      nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hxy)]
    · exact (sub_pos.mpr hs).le
  have hsign_pos (x : ℝ) (hx : 0 ≤ x) (hv : v x ≤ k * a) :
      0 ≤ deriv f x := by
    rw [(hd x).deriv]
    have hp := Real.rpow_pos_of_pos (hden x hx) (s - 1)
    have hb : x ^ (s - 1) ≤ k * a * (P + a * x) ^ (s - 1) := by
      change (x / (P + a * x)) ^ (s - 1) ≤ k * a at hv
      rw [Real.div_rpow hx (hden x hx).le] at hv
      exact (div_le_iff₀ hp).mp hv
    exact mul_nonneg hs0.le (sub_nonneg.mpr hb)
  have hsign_neg (x : ℝ) (hx : 0 ≤ x) (hv : k * a ≤ v x) :
      deriv f x ≤ 0 := by
    rw [(hd x).deriv]
    have hp := Real.rpow_pos_of_pos (hden x hx) (s - 1)
    have hb : k * a * (P + a * x) ^ (s - 1) ≤ x ^ (s - 1) := by
      change k * a ≤ (x / (P + a * x)) ^ (s - 1) at hv
      rw [Real.div_rpow hx (hden x hx).le] at hv
      exact (le_div_iff₀ hp).mp hv
    exact mul_nonpos_of_nonneg_of_nonpos hs0.le (sub_nonpos.mpr hb)
  by_cases hv : v t ≤ k * a
  · have hm : MonotoneOn f (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) t := interior_subset hx
      exact hsign_pos x hxi.1 ((hmono hxi.1 ht.1 hxi.2).trans hv)
    have hbound := hm ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    left
    simpa only [f, mul_zero, add_zero, Real.zero_rpow hs0.ne', sub_zero] using hbound
  · have hm : AntitoneOn f (Set.Icc t T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t T) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro x hx
      have hxi : x ∈ Set.Icc t T := interior_subset hx
      exact hsign_neg x (ht.1.trans hxi.1)
        ((le_of_not_ge hv).trans (hmono ht.1 (ht.1.trans hxi.1) hxi.1))
    exact Or.inr (hm ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2)

end HlawkaSchatten.AboveExponent
