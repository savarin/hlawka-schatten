/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherSideSoundness
public import HlawkaSchatten.AboveExponent.Calculus.OneTSideClipping

/-!
# Uniform original side comparison on all six rows

Every literal coefficient guard and power comparison is discharged.
Both clipped branches and the closed endpoint z=1 are retained explicitly.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- The original clipped affine expression is paid throughout the entire closed(d,t) square. -/
theorem oneT_side_row_family (row : Fin 6) {d t : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let P := parameterAt row
    let N : ℝ := sideNAt row
    let w := min ((P.v : ℝ) / 2) ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2))
    2 * d ^ 2 * ((P.k : ℝ) - (P.L : ℝ) * (1 + d) / 2 - w * (1 - d * t)) * (1 - t ^ 2) <
      (P.D : ℝ) * (1 + d) ^ 2 := by
  let P := parameterAt row
  let N : ℝ := sideNAt row
  let c := (P.v : ℝ) / 2
  let w := min c ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2))
  let C := (P.k : ℝ) - (P.L : ℝ) * (1 + d) / 2 - w * (1 - d * t)
  let E1 := (P.k : ℝ) - c - (P.L : ℝ) / 2 - ((P.L : ℝ) / 2 - c * t) * d
  let E2 := (P.k : ℝ) - 3 * N / 10 - (P.L : ℝ) / 2 - ((P.L : ℝ) / 2 + 2 * N / 5 - c * t) * d
  change 2 * d ^ 2 * C * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2
  have hguards := side_row_real_guards row
  have hN : 0 ≤ N := by
    dsimp only [N]
    exact_mod_cast hguards.1.le
  have hvN : (P.v : ℝ) ≤ 4 * N / 5 := by
    dsimp only [P, N]
    exact_mod_cast hguards.2.1
  have hupper : w ≤ c := min_le_left _ _
  have hfac : 0 ≤ 1 - t ^ 2 := by
    have hh := (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
    nlinarith only [hh]
  have hfirst : 2 * d ^ 2 * E1 * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2 := by
    have hh := side_family_actual row false (by intro h; cases h) hd.1 ht
    simp only [sideCoefficientsAt, Bool.false_eq_true, ↓reduceIte] at hh
    convert! hh using 1 <;> dsimp only [E1, c, P, sideCoefficientsAt] <;> push_cast <;> ring
  by_cases hrow : row.val < 4
  · have hsecond : 2 * d ^ 2 * E2 * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2 := by
      have hh := side_family_actual row true (by intro _; exact hrow) hd.1 ht
      simp only [sideCoefficientsAt, ↓reduceIte] at hh
      convert! hh using 1 <;> dsimp only [E2, c, N, P, sideCoefficientsAt] <;> push_cast <;> ring
    have hlower := oneT_side_rational_weight_lower hN hvN hd
    change min c (3 * N / 10 + 2 * N * d / 5) ≤ w at hlower
    have hwt := mul_le_mul_of_nonneg_right hupper (mul_nonneg hd.1 ht.1)
    have hchoice : C ≤ E1 ∨ C ≤ E2 := by
      rcases le_total c (3 * N / 10 + 2 * N * d / 5) with hc | hc
      · have hw : c ≤ w := by simpa only [min_eq_left hc] using hlower
        left
        dsimp only [C, E1]
        nlinarith only [hw, hwt]
      · have hw : 3 * N / 10 + 2 * N * d / 5 ≤ w := by
          simpa only [min_eq_right hc] using hlower
        right
        dsimp only [C, E2]
        nlinarith only [hw, hwt]
    rcases hchoice with hc | hc
    · have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * d ^ 2)) hfac
      exact hh.trans_lt hfirst
    · have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * d ^ 2)) hfac
      exact hh.trans_lt hsecond
  · have hvN' : (P.v : ℝ) ≤ 3 * N / 5 := by
      dsimp only [P, N]
      exact_mod_cast hguards.2.2.1 (Nat.le_of_not_gt hrow)
    have hw : w = c := oneT_side_rational_weight_constant hN hd.1 hvN'
    have hC : C = E1 := by dsimp only [C, E1]; rw [hw]; ring
    rw [hC]
    exact hfirst

/-- Original strict side estimate(9), valid for every physical angle on every original row. -/
theorem oneT_side_row_angular (row : Fin 6) {z f : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hf : f ∈ Set.Icc (0 : ℝ) (1 - z)) :
    let P := parameterAt row
    let N : ℝ := sideNAt row
    let w := min ((P.v : ℝ) / 2) ((N / 2) / (1 + 2 * z ^ 2 / 3))
    let B := ((P.k : ℝ) - w) * (1 + z) - (P.L : ℝ) + w * f
    B * ((1 - z) ^ 2 - f ^ 2) < 2 * (1 + z) * (P.D : ℝ) := by
  let P := parameterAt row
  let N : ℝ := sideNAt row
  let w := min ((P.v : ℝ) / 2) ((N / 2) / (1 + 2 * z ^ 2 / 3))
  let B := ((P.k : ℝ) - w) * (1 + z) - (P.L : ℝ) + w * f
  change B * ((1 - z) ^ 2 - f ^ 2) < 2 * (1 + z) * (P.D : ℝ)
  have hDq := (side_family_domain row false (by intro h; cases h)).2.2.2.1
  change 0 < P.D at hDq
  have hD : (0 : ℝ) < P.D := by exact_mod_cast hDq
  rcases eq_or_lt_of_le hz.2 with he | he
  · subst z
    have hf0 : f = 0 := by linarith only [hf.1, hf.2]
    subst f
    nlinarith only [hD]
  · let d := (1 - z) / (1 + z)
    let t := f / (1 - z)
    let C := (P.k : ℝ) - (P.L : ℝ) * (1 + d) / 2 - w * (1 - d * t)
    have hden : 0 < 1 + z := by linarith only [hz.1]
    have hzn : 0 < 1 - z := sub_pos.mpr he
    have hchange := oneT_side_weight_z_change (N := N) hz
    have hd : d ∈ Set.Icc (0 : ℝ) 1 := hchange.1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hf.1 hzn.le, (div_le_one hzn).mpr hf.2⟩
    have hfamily : 2 * d ^ 2 * C * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2 := by
      have hh := oneT_side_row_family row hd ht
      have hw := hchange.2
      change (N / 2) / (1 + 2 * z ^ 2 / 3) =
        (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) at hw
      dsimp only [C, w]
      rw [hw]
      convert! hh using 1 <;> dsimp only [P, N] <;> ring
    have hid : (2 * (1 + z) * (P.D : ℝ) - B * ((1 - z) ^ 2 - f ^ 2)) * (1 + d) ^ 2 =
        2 * (1 + z) * ((P.D : ℝ) * (1 + d) ^ 2 - 2 * d ^ 2 * C * (1 - t ^ 2)) := by
      dsimp only [B, C, d, t]
      field_simp [hden.ne', hzn.ne']
      <;> ring
    have hpos : 0 < (2 * (1 + z) * (P.D : ℝ) - B * ((1 - z) ^ 2 - f ^ 2)) * (1 + d) ^ 2 := by
      rw [hid]
      exact mul_pos (by linarith only [hden]) (sub_pos.mpr hfamily)
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) (sq_nonneg (1 + d))
    exact (not_lt_of_ge hh) hpos

end HlawkaSchatten.AboveExponent.Checks.HighFinal
