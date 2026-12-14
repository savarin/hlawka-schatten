/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The actual unit-row remainder in a mixed short-input corner

The head powers remain common to both unit rows. The lost T diagonal
is paid through the same factor1-h*d3; independent row replacement is not used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The two original unit rows and their common T-head factor pay the mixed remainder E/(1-E). -/
theorem mixed_corner_unit_row_deficit {Y L X Z z h d1 d2 d3 E : ℝ}
    (hY : Y ∈ Set.Icc (0 : ℝ) 1) (hL : L ∈ Set.Icc (0 : ℝ) 1)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hhz : h ≤ z)
    (hd3 : d3 ∈ Set.Icc (0 : ℝ) 1)
    (hE : h ≤ E) (hE1 : E < 1)
    (hd1 : d1 ≤ 1 - h * d3) (hd2 : d2 ≤ 1 - h * d3)
    (hrow1 : Y * d1 + X * d2 + z * d3 = 1)
    (hrow2 : L * d1 + Z * d2 + h * d3 = 1)
    (hbudget : X + Z + z - h ≤ E) :
    2 - Y - L ≤ E / (1 - E) := by
  let F := 1 - h * d3
  have hhd3 := mul_le_mul_of_nonneg_left hd3.2 hh
  have hFmin : 1 - E ≤ F := by dsimp only [F]; nlinarith only [hhd3, hE]
  have hF : 0 < F := (sub_pos.mpr hE1).trans_le hFmin
  have hF1 : F ≤ 1 := by dsimp only [F]; nlinarith only [mul_nonneg hh hd3.1]
  have hsum1 : 1 ≤ (Y + X) * F + z * d3 := by
    have h1 := mul_le_mul_of_nonneg_left hd1 hY.1
    have h2 := mul_le_mul_of_nonneg_left hd2 hX
    dsimp only [F]
    nlinarith only [h1, h2, hrow1]
  have hsum2 : F ≤ (L + Z) * F := by
    have h1 := mul_le_mul_of_nonneg_left hd1 hL.1
    have h2 := mul_le_mul_of_nonneg_left hd2 hZ
    dsimp only [F]
    nlinarith only [h1, h2, hrow2]
  have hLZ : 1 ≤ L + Z := by
    apply (mul_le_mul_iff_left₀ hF).mp
    convert! hsum2 using 1 <;> ring
  have hfirst : F * (1 - Y - X) ≤ (z - h) * d3 := by
    dsimp only [F] at hsum1 ⊢
    nlinarith only [hsum1]
  have hsecond : F * (1 - L) ≤ F * Z :=
    mul_le_mul_of_nonneg_left (by linarith only [hLZ] : 1 - L ≤ Z) hF.le
  have hsmall := mul_le_mul_of_nonneg_left hF1 (add_nonneg hX hZ)
  have hlast := mul_le_mul_of_nonneg_left hd3.2 (sub_nonneg.mpr hhz)
  have htotal : F * (2 - Y - L) ≤ E := by
    nlinarith only [hfirst, hsecond, hsmall, hlast, hbudget]
  have hmissing : 0 ≤ 2 - Y - L := by linarith only [hY.2, hL.2]
  have hchange := mul_le_mul_of_nonneg_right hFmin hmissing
  apply (le_div_iff₀ (sub_pos.mpr hE1)).mpr
  nlinarith only [hchange, htotal]

/-- In the all-D short columns the original unit-row remainder is at most their joint p-power. -/
theorem negative_corner_unit_row_deficit {Y L X Z z h d1 d2 d3 E : ℝ}
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (hd3 : d3 ≤ 1)
    (hrow1 : Y * d1 + X * d2 + z * d3 = 1)
    (hrow2 : L * d1 + Z * d2 + h * d3 = 1)
    (hbudget : X + Z + z + h ≤ E) : 2 - Y - L ≤ E := by
  have h1 := mul_le_mul_of_nonneg_left hd1 hY
  have h2 := mul_le_mul_of_nonneg_left hd2 hX
  have h3 := mul_le_mul_of_nonneg_left hd3 hz
  have h4 := mul_le_mul_of_nonneg_left hd1 hL
  have h5 := mul_le_mul_of_nonneg_left hd2 hZ
  have h6 := mul_le_mul_of_nonneg_left hd3 hh
  nlinarith only [h1, h2, h3, h4, h5, h6, hrow1, hrow2, hbudget]

end HlawkaSchatten.AboveExponent
