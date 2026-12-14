/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Original T projection curves

The original curve is a two-coordinate norm. Its convexity and the
convexity of its positive powers retain both endpoint axes.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction

noncomputable def tProjectionCurve (s G H : ℝ) : ℝ := (G + (1 - G) * H ^ s) ^ (1 / s)

/-- The original T projection curve is exactly a two-coordinate norm, including G=0 or1. -/
theorem tProjectionCurve_eq_lpNorm {s G H : ℝ} (hs : 0 < s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : 0 ≤ H) :
    tProjectionCurve s G H =
      lpNorm s (![G ^ (1 / s), (1 - G) ^ (1 / s) * H] : Fin 2 → ℝ) := by
  have hA : 0 ≤ 1 - G := sub_nonneg.mpr hG.2
  have hfirst : |G ^ (1 / s)| ^ s = G := by
    rw [abs_of_nonneg (Real.rpow_nonneg hG.1 _), ← Real.rpow_mul hG.1,
      one_div_mul_cancel hs.ne', Real.rpow_one]
  have hsecond : |(1 - G) ^ (1 / s) * H| ^ s = (1 - G) * H ^ s := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hA _) hH),
      Real.mul_rpow (Real.rpow_nonneg hA _) hH, ← Real.rpow_mul hA,
      one_div_mul_cancel hs.ne', Real.rpow_one]
  simp only [lpNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, hfirst, hsecond]
  rfl

/-- The original projection curve retains its closed unit interval. -/
theorem tProjectionCurve_mem {s G H : ℝ} (hs : 0 < s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : H ∈ Set.Icc (0 : ℝ) 1) :
    tProjectionCurve s G H ∈ Set.Icc (0 : ℝ) 1 := by
  have hA : 0 ≤ 1 - G := sub_nonneg.mpr hG.2
  have hHp : H ^ s ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hH.1 hH.2 hs.le
  have hbase : 0 ≤ G + (1 - G) * H ^ s :=
    add_nonneg hG.1 (mul_nonneg hA (Real.rpow_nonneg hH.1 s))
  have hbase1 : G + (1 - G) * H ^ s ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hHp hA
    nlinarith only [hh]
  refine ⟨Real.rpow_nonneg hbase _, ?_⟩
  simpa only [tProjectionCurve, Real.one_rpow] using
    Real.rpow_le_rpow hbase hbase1 (one_div_nonneg.mpr hs.le)

/-- The original T projection is convex in its diagonal coordinate on the entire nonnegative ray. -/
theorem tProjectionCurve_convex_mix {s G H K a b : ℝ} (hs : 1 ≤ s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tProjectionCurve s G (a * H + b * K) ≤
      a * tProjectionCurve s G H + b * tProjectionCurve s G K := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hmix : 0 ≤ a * H + b * K := add_nonneg (mul_nonneg ha hH) (mul_nonneg hb hK)
  rw [tProjectionCurve_eq_lpNorm hs0 hG hmix, tProjectionCurve_eq_lpNorm hs0 hG hH,
    tProjectionCurve_eq_lpNorm hs0 hG hK]
  have he : (![G ^ (1 / s), (1 - G) ^ (1 / s) * (a * H + b * K)] : Fin 2 → ℝ) =
      a • ![G ^ (1 / s), (1 - G) ^ (1 / s) * H] +
        b • ![G ^ (1 / s), (1 - G) ^ (1 / s) * K] := by
    ext i
    fin_cases i
    · change G ^ (1 / s) = a * G ^ (1 / s) + b * G ^ (1 / s)
      calc
        _ = (a + b) * G ^ (1 / s) := by rw [hab, one_mul]
        _ = _ := by ring
    · change (1 - G) ^ (1 / s) * (a * H + b * K) =
        a * ((1 - G) ^ (1 / s) * H) + b * ((1 - G) ^ (1 / s) * K)
      ring
  rw [he]
  simpa only [lpNorm_smul hs0, abs_of_nonneg ha, abs_of_nonneg hb] using
    lpNorm_add hs (a • (![G ^ (1 / s), (1 - G) ^ (1 / s) * H] : Fin 2 → ℝ))
      (b • (![G ^ (1 / s), (1 - G) ^ (1 / s) * K] : Fin 2 → ℝ))

/-- The p-powers used in the SAME original endpoint score are convex too. -/
theorem tProjectionCurve_power_convex_mix {s p G H K a b : ℝ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tProjectionCurve s G (a * H + b * K) ^ p ≤
      a * tProjectionCurve s G H ^ p + b * tProjectionCurve s G K ^ p := by
  have hnonneg (T : ℝ) (hT : 0 ≤ T) : 0 ≤ tProjectionCurve s G T :=
    Real.rpow_nonneg (add_nonneg hG.1
      (mul_nonneg (sub_nonneg.mpr hG.2) (Real.rpow_nonneg hT s))) _
  have hmix := tProjectionCurve_convex_mix hs hG hH hK ha hb hab
  have hm0 := add_nonneg (mul_nonneg ha hH) (mul_nonneg hb hK)
  have hpower := Real.rpow_le_rpow (hnonneg _ hm0) hmix (zero_le_one.trans hp)
  have hconv := (convexOn_rpow hp).2 (hnonneg H hH) (hnonneg K hK) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hpower.trans hconv

end HlawkaSchatten.AboveExponent
