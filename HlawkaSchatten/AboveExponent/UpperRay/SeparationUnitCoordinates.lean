/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPowerIdentities
public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! # Actual unit-pair mass, heavy coordinates and original three-root chord -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks

theorem separation_pair_unit_norm {p : ℝ} (hp : 0 < p) (X : SharpTriple p) (i : Fin 3) :
    lpNorm p (fun m => X.pairUnit i m) = 1 := by
  have he : (fun m => X.pairUnit i m) =
      (1 / lpNorm p (stationarityPair X.inputs i)) • stationarityPair X.inputs i := by
    ext m
    unfold SharpTriple.pairUnit
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, lpNorm_smul hp, abs_of_pos (one_div_pos.mpr (X.pair_pos i))]
  field_simp [(X.pair_pos i).ne']

theorem separation_pair_unit_power_sum {p : ℝ} (hp : 0 < p) (X : SharpTriple p) (i : Fin 3) :
    (∑ m, |X.pairUnit i m| ^ p) = 1 := by
  have h := lpNorm_rpow hp (fun m => X.pairUnit i m)
  rw [separation_pair_unit_norm hp X i, Real.one_rpow] at h
  simpa only [Real.norm_eq_abs] using h.symm

theorem separation_pair_unit_abs_le_one {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i m : Fin 3) : |X.pairUnit i m| ≤ 1 := by
  have h := norm_apply_le_lpNorm (by linarith only [hp] : (1 : ℝ) ≤ p) (fun m => X.pairUnit i m) m
  rw [separation_pair_unit_norm (by linarith only [hp]) X i] at h
  exact h

theorem separation_total_abs_le_one {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (m : Fin 3) : |stationarityTotal X.inputs m| ≤ 1 := by
  have h := norm_apply_le_lpNorm (by linarith only [hp] : (1 : ℝ) ≤ p) (stationarityTotal X.inputs) m
  rwa [X.total_one] at h

/-- Actual unit mass, rather than a free head assumption, supplies one original heavy coordinate per pair. -/
theorem separation_heavy_coordinate_exists {p : ℝ} (hp : 0 < p) (X : SharpTriple p) (i : Fin 3) :
    ∃ m : Fin 3, (3 : ℝ) ^ (-(1 / p)) ≤ |X.pairUnit i m| := by
  classical
  let a := (3 : ℝ) ^ (-(1 / p))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have haPow : a ^ p = (1 / 3 : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have he : -(1 / p) * p = (-1 : ℝ) := by field_simp
    rw [he, Real.rpow_neg_one]
    norm_num
  by_contra hn
  push_neg at hn
  have h0 := Real.rpow_lt_rpow (abs_nonneg (X.pairUnit i 0)) (hn 0) hp
  have h1 := Real.rpow_lt_rpow (abs_nonneg (X.pairUnit i 1)) (hn 1) hp
  have h2 := Real.rpow_lt_rpow (abs_nonneg (X.pairUnit i 2)) (hn 2) hp
  have hs := separation_pair_unit_power_sum hp X i
  rw [Fin.sum_univ_three] at hs
  change |X.pairUnit i 0| ^ p < a ^ p at h0
  change |X.pairUnit i 1| ^ p < a ^ p at h1
  change |X.pairUnit i 2| ^ p < a ^ p at h2
  nlinarith only [h0, h1, h2, haPow, hs]

theorem separation_three_root_anchor : (3 : ℝ) ^ (4 / 17 : ℝ) ≤ (162 / 125 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 3) (b := 1) (c := 162) (d := 125) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

/-- Original chord for 3^(1/p), with h=p0/p on the whole closed ray. -/
theorem separation_three_root_chord {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 : ℝ) ^ (1 / p) ≤ 1 + (37 / 125 : ℝ) * ((17 / 4 : ℝ) / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  let h := (17 / 4 : ℝ) / p
  have hh := upperRay_h_parameters hp
  have hc := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 3)).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 / 17 : ℝ))
    (sub_nonneg.mpr hh.2.1) hh.1.le (by ring : (1 - h) + h = 1)
  simp only [smul_eq_mul] at hc
  have he : (1 - h) * 0 + h * (4 / 17 : ℝ) = 1 / p := by
    dsimp only [h]
    field_simp
    <;> ring
  rw [he, Real.rpow_zero] at hc
  have hm := mul_le_mul_of_nonneg_left separation_three_root_anchor hh.1.le
  change (3 : ℝ) ^ (1 / p) ≤ 1 + (37 / 125 : ℝ) * h
  nlinarith only [hc, hm]

end HlawkaSchatten.AboveExponent.UpperRay
