/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyIntegratingFactor

/-!
# The actual positive-column response and its original tangent

The closed x=0,t=0 axis is included. The denominator is at least one
throughout the genuine domain 0<=x<=1 and t>=x.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def positiveColumnResponse (s x t : ℝ) : ℝ :=
  t / (1 + t ^ s - x ^ s) ^ (1 / s)

private theorem response_base_ge_one {s x t : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hxt : x ≤ t) :
    1 ≤ 1 + t ^ s - x ^ s := by
  have hp := Real.rpow_le_rpow hx hxt (by linarith only [hs] : 0 ≤ s)
  linarith only [hp]

/-- Differentiate on the whole genuine closed domain, including the zero axis. -/
theorem positiveColumnResponse_hasDerivAt {s x t : ℝ} (hs : 1 < s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    HasDerivAt (positiveColumnResponse s x)
      ((1 - x ^ s) / ((1 + t ^ s - x ^ s) ^ (1 / s) * (1 + t ^ s - x ^ s))) t := by
  let B := 1 + t ^ s - x ^ s
  let R := B ^ (1 / s)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hB1 : 1 ≤ B := response_base_ge_one hs hx.1 hxt
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hR : 0 < R := Real.rpow_pos_of_pos hB _
  have ht0 : 0 ≤ t := hx.1.trans hxt
  have hmul : t ^ (s - 1) * t = t ^ s := by
    by_cases ht : t = 0
    · rw [ht, mul_zero, Real.zero_rpow hs0.ne']
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      calc
        _ = t ^ ((s - 1) + 1) := by rw [Real.rpow_add htpos, Real.rpow_one]
        _ = _ := by congr 1; ring
  have hbase : HasDerivAt (fun u : ℝ => 1 + u ^ s - x ^ s) (s * t ^ (s - 1)) t := by
    convert! ((Real.hasDerivAt_rpow_const (Or.inr hs.le)).const_add 1).sub_const (x ^ s) using 1
  have hroot : HasDerivAt (fun u : ℝ => (1 + u ^ s - x ^ s) ^ (1 / s))
      (R * t ^ (s - 1) / B) t := by
    have hd := hbase.rpow_const (p := 1 / s) (Or.inl hB.ne')
    convert! hd using 1
    change R * t ^ (s - 1) / B = (s * t ^ (s - 1)) * (1 / s) * B ^ (1 / s - 1)
    rw [Real.rpow_sub hB, Real.rpow_one]
    change R * t ^ (s - 1) / B = (s * t ^ (s - 1)) * (1 / s) * (R / B)
    field_simp [hs0.ne', hB.ne']
    <;> ring
  have hnum : R - t * (R * t ^ (s - 1) / B) = R * (1 - x ^ s) / B := by
    field_simp [hB.ne']
    dsimp only [B]
    linear_combination -hmul
  have hd := (hasDerivAt_id t).div hroot hR.ne'
  convert! hd using 1
  change (1 - x ^ s) / (R * B) = (1 * R - t * (R * t ^ (s - 1) / B)) / R ^ 2
  rw [one_mul, hnum]
  field_simp [hR.ne', hB.ne']

/-- The original tangent bound includes both endpoint x values and every t>=x. -/
theorem positiveColumnResponse_le_tangent {s x t : ℝ} (hs : 1 < s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    positiveColumnResponse s x t ≤ x + (1 - x ^ s) * (t - x) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hcoef : 0 ≤ 1 - x ^ s := by
    have hp := Real.rpow_le_rpow hx.1 hx.2 hs0.le
    rw [Real.one_rpow] at hp
    linarith only [hp]
  have hd (u : ℝ) (hu : u ∈ Set.Icc x t) := positiveColumnResponse_hasDerivAt hs hx hu.1
  have hc : ContinuousOn (positiveColumnResponse s x) (Set.Icc x t) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (positiveColumnResponse s x) (interior (Set.Icc x t)) :=
    fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hbound (u : ℝ) (hu : u ∈ interior (Set.Icc x t)) :
      deriv (positiveColumnResponse s x) u ≤ 1 - x ^ s := by
    rw [(hd u (interior_subset hu)).deriv]
    have hb : 1 ≤ 1 + u ^ s - x ^ s := response_base_ge_one hs hx.1 (interior_subset hu).1
    have hr : (1 : ℝ) ≤ (1 + u ^ s - x ^ s) ^ (1 / s) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hb
        (one_div_pos.mpr hs0).le
    have hden : 1 ≤ (1 + u ^ s - x ^ s) ^ (1 / s) * (1 + u ^ s - x ^ s) := by
      nlinarith only [hr, hb, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hb)]
    exact div_le_self hcoef hden
  have hm := (convex_Icc x t).image_sub_le_mul_sub_of_deriv_le hc hdiff hbound
    x ⟨le_rfl, hxt⟩ t ⟨hxt, le_rfl⟩ hxt
  have he : positiveColumnResponse s x x = x := by
    unfold positiveColumnResponse
    rw [show (1 : ℝ) + x ^ s - x ^ s = 1 by ring, Real.one_rpow, div_one]
  rw [he] at hm
  linarith only [hm]

end HlawkaSchatten.AboveExponent
