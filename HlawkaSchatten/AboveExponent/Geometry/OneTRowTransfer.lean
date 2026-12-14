/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherUniformSupport
public import HlawkaSchatten.AboveExponent.Geometry.OneTPairTransfer

/-!
# The original capped pair-deficit transfer has no scalar-envelope debt

The same six checked rows supply both scalar estimates. The minimum
length deficit is used at the same exponent and capped by the original v,h.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Checks.HighFinal

/-- The original capped pair transfer, with all finite row and scalar-envelope hypotheses discharged. -/
theorem oneT_row_capped_pair_transfer (row : Fin 6) {s x z t j b m d : ℝ}
    (hs : 1 < s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) x) (hxt : x ≤ t)
    (hj : 0 ≤ j) (hb : 0 ≤ b) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hdef : min b m * j / s ≤ d) :
    let P := parameterAt row
    let i := min (P.v : ℝ) ((P.h : ℝ) * j)
    m * (x - z) * ((P.L : ℝ) - ((P.k : ℝ) - i) * (1 - x)) ≤
      b * ((P.L : ℝ) * (t - positiveColumnResponse s x t) +
        (1 - (P.L : ℝ)) * (1 - positiveColumnResponse s x t) + (P.D : ℝ)) + d := by
  let P := parameterAt row
  let i := min (P.v : ℝ) ((P.h : ℝ) * j)
  let Q := (P.h : ℝ) * (P.U : ℝ)
  have hP := support_parameter_domain row
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hv : (0 : ℝ) < P.v := by exact_mod_cast hP.2.2.1
  have hh : (0 : ℝ) < P.h := by exact_mod_cast hP.2.1
  have hu : (1 : ℝ) < P.U := by exact_mod_cast hP.1
  have hQ : 0 < Q := mul_pos hh (zero_lt_one.trans hu)
  have hL : (P.L : ℝ) < 1 := by exact_mod_cast hP.2.2.2.2.2.1
  have hkL : (P.k : ℝ) ≤ P.L := by exact_mod_cast hP.2.2.2.2.1
  have hkQ : (P.k : ℝ) < Q := by
    dsimp only [P, Q]
    exact_mod_cast hP.2.2.2.2.2.2.1
  have hdisc : ((P.L : ℝ) + Q - (P.k : ℝ)) ^ 2 < 4 * (Q - (P.k : ℝ)) := by
    dsimp only [P, Q]
    exact_mod_cast hP.2.2.2.2.2.2.2
  have hi : 0 ≤ i := le_min hv.le (mul_nonneg hh.le hj)
  have hiv : i ≤ (P.v : ℝ) := min_le_left _ _
  have hik : i ≤ (P.k : ℝ) := hiv.trans (by exact_mod_cast hP.2.2.2.1.le)
  have hiratio : i / Q ≤ j / s := by
    apply (div_le_div_iff₀ hQ hs0).mpr
    have hcap : i ≤ (P.h : ℝ) * j := min_le_right _ _
    have hfirst := mul_le_mul_of_nonneg_right hcap hs0.le
    have hsecond := mul_le_mul_of_nonneg_left hsU (mul_nonneg hh.le hj)
    dsimp only [Q]
    nlinarith only [hfirst, hsecond]
  have hpaid : min b m * (i / Q) ≤ d := by
    have hh' := mul_le_mul_of_nonneg_left hiratio (le_min hb hm)
    have he : min b m * (j / s) = min b m * j / s := by ring
    exact (hh'.trans_eq he).trans hdef
  have henv := oneT_uniform_scalar_envelope row hs hsU hx ⟨hi, hiv⟩ hxt
  have henv0 := oneT_uniform_scalar_envelope row hs hsU hx ⟨le_rfl, hv.le⟩ hxt
  exact oneT_pair_deficit_transfer hL hkL hi hik hQ hkQ hdisc hx hz hb hm hd hgeom hpaid
    (by convert! henv using 1 <;> simp only [P, Q])
    (by convert! henv0 using 1 <;> simp only [P, Q, sub_zero, zero_div, mul_zero, add_zero])

end HlawkaSchatten.AboveExponent
