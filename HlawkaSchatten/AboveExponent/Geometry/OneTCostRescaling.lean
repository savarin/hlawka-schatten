/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.OneTRowTransfer

/-!
# Original physical-to-table cost rescaling

All terms retain the same actual lengths and response. The actual
parameter upper bound and gap lower bound stay explicit, without a finite oracle.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The genuine scalar response lies in the closed unit interval, including every closed axis. -/
theorem positiveColumnResponse_mem_unit {s x t : ℝ} (hs : 1 < s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    positiveColumnResponse s x t ∈ Set.Icc (0 : ℝ) 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht : 0 ≤ t := hx.1.trans hxt
  let B := 1 + t ^ s - x ^ s
  have hxp : x ^ s ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hs0.le
  have hB1 : 1 ≤ B := by
    have hh := Real.rpow_le_rpow hx.1 hxt hs0.le
    dsimp only [B]
    linarith only [hh]
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have htB : t ^ s ≤ B := by dsimp only [B]; linarith only [hxp]
  have hd : 0 < B ^ (1 / s) := Real.rpow_pos_of_pos hB _
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ht s) htB (one_div_pos.mpr hs0).le
  rw [← Real.rpow_mul ht, mul_one_div_cancel hs0.ne', Real.rpow_one] at hroot
  exact ⟨div_nonneg ht hd.le, (div_le_one hd).mpr hroot⟩

/-- The original L/L0 cost comparison retains the pair deficit and nonnegative response complement. -/
theorem oneT_pair_cost_rescale {L L0 D Delta t Y b d : ℝ} (hL : 0 ≤ L) (hL0 : 0 < L0)
    (hLL0 : L ≤ L0) (hD : 0 ≤ D) (hDelta : D ≤ Delta) (hY : Y ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (L / L0) * (b * (L0 * (t - Y) + (1 - L0) * (1 - Y) + D) + d) ≤
      b * (L * (t - Y) + (1 - L) * (1 - Y) + Delta) + d := by
  let rho := L / L0
  have hr0 : 0 ≤ rho := div_nonneg hL hL0.le
  have hr1 : rho ≤ 1 := (div_le_one hL0).mpr hLL0
  have hgap : 0 ≤ Delta - rho * D := by
    have hh := mul_le_mul_of_nonneg_right hr1 hD
    nlinarith only [hh, hDelta]
  have hfirst := mul_nonneg (sub_nonneg.mpr hr1)
    (add_nonneg (mul_nonneg hb (sub_nonneg.mpr hY)) hd)
  have hsecond := mul_nonneg hb hgap
  have hid : b * (L * (t - Y) + (1 - L) * (1 - Y) + Delta) + d -
      rho * (b * (L0 * (t - Y) + (1 - L0) * (1 - Y) + D) + d) =
      (1 - rho) * (b * (1 - Y) + d) + b * (Delta - rho * D) := by
    dsimp only [rho]
    field_simp [hL0.ne']
    <;> ring
  change rho * (b * (L0 * (t - Y) + (1 - L0) * (1 - Y) + D) + d) ≤ _
  nlinarith only [hid, hfirst, hsecond]

/-- The actual total cost upper bound implies the exact normalized table cost upper bound. -/
theorem oneT_normalized_cost_upper {L L0 D Delta m z S : ℝ} (hL : 0 < L) (hL0 : 0 < L0)
    (hLL0 : L ≤ L0) (hD : 0 ≤ D) (hDelta : D ≤ Delta) (hm : 0 < m)
    (hcost : (L / L0) * m * S ≤ m * (L * (1 - z) - Delta)) :
    S ≤ L0 * (1 - z) - D := by
  let rho := L / L0
  have hr : 0 < rho := div_pos hL hL0
  have hr1 : rho ≤ 1 := (div_le_one hL0).mpr hLL0
  have hgap : 0 ≤ Delta - rho * D := by
    have hh := mul_le_mul_of_nonneg_right hr1 hD
    nlinarith only [hh, hDelta]
  have hnonneg := mul_nonneg hm.le hgap
  have hid : (rho * m) * (L0 * (1 - z) - D) - m * (L * (1 - z) - Delta) =
      m * (Delta - rho * D) := by
    dsimp only [rho]
    field_simp [hL0.ne']
    <;> ring
  have hup : m * (L * (1 - z) - Delta) ≤ (rho * m) * (L0 * (1 - z) - D) := by
    nlinarith only [hid, hnonneg]
  have hscaled : (rho * m) * S ≤ (rho * m) * (L0 * (1 - z) - D) := by
    change rho * m * S ≤ _ at hcost
    exact hcost.trans hup
  exact (mul_le_mul_iff_right₀ (mul_pos hr hm)).mp (by convert! hscaled using 1 <;> ring)

end HlawkaSchatten.AboveExponent
