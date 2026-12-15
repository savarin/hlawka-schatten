/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeAnchors
public import Mathlib.Tactic
/-! # Original Q4 opposite-sign small and large V comparisons -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

noncomputable def separationOppositeLargePolynomial (t V U H : ℝ) : ℝ :=
  let D := (7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - H)
  let E := (447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)
  let sig := (361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)
  let B := E + 2 * (1 - sig)
  let N := V + 2 * sig * (V - 1) - D
  t * (D * B + E * N) + (1 - t) * ((57 / 100 : ℝ) * B +
    (69 / 100 : ℝ) * ((V - (83 / 50 : ℝ)) * B + N)) - V * B * (1 - H + H * U)

theorem separation_original_large_00 {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < separationOppositeLargePolynomial (69 / 100 : ℝ) (27 / 20 : ℝ) (837802079 / 1000000000 : ℝ) H := by
  have hd : 0 ≤ 1 - H := sub_nonneg.mpr hH1
  have he : separationOppositeLargePolynomial (69 / 100 : ℝ) (27 / 20 : ℝ) (837802079 / 1000000000 : ℝ) H =
    (1172753356491 / 100000000000000 : ℝ) +
      (6216207043509 / 100000000000000 : ℝ) * H ^ 0 * (1 - H) ^ 5 +
      (3337435706373 / 20000000000000 : ℝ) * H ^ 1 * (1 - H) ^ 4 +
      (1656284477367 / 10000000000000 : ℝ) * H ^ 2 * (1 - H) ^ 3 +
      (1172753356491 / 10000000000000 : ℝ) * H ^ 3 * (1 - H) ^ 2 +
      (377368468749 / 4000000000000 : ℝ) * H ^ 4 * (1 - H) ^ 1 +
      (3798551439129 / 100000000000000 : ℝ) * H ^ 5 * (1 - H) ^ 0 := by
    unfold separationOppositeLargePolynomial
    ring
  rw [he]
  positivity

theorem separation_original_large_01 {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < separationOppositeLargePolynomial (69 / 100 : ℝ) (2 / 1 : ℝ) (837802079 / 1000000000 : ℝ) H := by
  have hd : 0 ≤ 1 - H := sub_nonneg.mpr hH1
  have he : separationOppositeLargePolynomial (69 / 100 : ℝ) (2 / 1 : ℝ) (837802079 / 1000000000 : ℝ) H =
    (12344720103 / 250000000000 : ℝ) +
      (200038527897 / 250000000000 : ℝ) * H ^ 0 * (1 - H) ^ 5 +
      (754285542501 / 250000000000 : ℝ) * H ^ 1 * (1 - H) ^ 4 +
      (8398204533 / 1953125000 : ℝ) * H ^ 2 * (1 - H) ^ 3 +
      (174895641159 / 62500000000 : ℝ) * H ^ 3 * (1 - H) ^ 2 +
      (191204119119 / 250000000000 : ℝ) * H ^ 4 * (1 - H) ^ 1 +
      (12344720103 / 250000000000 : ℝ) * H ^ 5 * (1 - H) ^ 0 := by
    unfold separationOppositeLargePolynomial
    ring
  rw [he]
  positivity

theorem separation_original_large_10 {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < separationOppositeLargePolynomial (1 / 1 : ℝ) (27 / 20 : ℝ) (478341101 / 500000000 : ℝ) H := by
  have hd : 0 ≤ 1 - H := sub_nonneg.mpr hH1
  have he : separationOppositeLargePolynomial (1 / 1 : ℝ) (27 / 20 : ℝ) (478341101 / 500000000 : ℝ) H =
    (1042075618239 / 5000000000000 : ℝ) +
      (1997203381761 / 5000000000000 : ℝ) * H ^ 0 * (1 - H) ^ 5 +
      (9172620938813 / 5000000000000 : ℝ) * H ^ 1 * (1 - H) ^ 4 +
      (1036044884007 / 312500000000 : ℝ) * H ^ 2 * (1 - H) ^ 3 +
      (3666615654267 / 1250000000000 : ℝ) * H ^ 3 * (1 - H) ^ 2 +
      (6307237648247 / 5000000000000 : ℝ) * H ^ 4 * (1 - H) ^ 1 +
      (1042075618239 / 5000000000000 : ℝ) * H ^ 5 * (1 - H) ^ 0 := by
    unfold separationOppositeLargePolynomial
    ring
  rw [he]
  positivity

theorem separation_original_large_11 {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < separationOppositeLargePolynomial (1 / 1 : ℝ) (2 / 1 : ℝ) (478341101 / 500000000 : ℝ) H := by
  have hd : 0 ≤ 1 - H := sub_nonneg.mpr hH1
  have he : separationOppositeLargePolynomial (1 / 1 : ℝ) (2 / 1 : ℝ) (478341101 / 500000000 : ℝ) H =
    (4177532157 / 125000000000 : ℝ) +
      (163037467843 / 125000000000 : ℝ) * H ^ 0 * (1 - H) ^ 5 +
      (651535432919 / 125000000000 : ℝ) * H ^ 1 * (1 - H) ^ 4 +
      (61284938991 / 7812500000 : ℝ) * H ^ 2 * (1 - H) ^ 3 +
      (165709788121 / 31250000000 : ℝ) * H ^ 3 * (1 - H) ^ 2 +
      (174955625861 / 125000000000 : ℝ) * H ^ 4 * (1 - H) ^ 1 +
      (4177532157 / 125000000000 : ℝ) * H ^ 5 * (1 - H) ^ 0 := by
    unfold separationOppositeLargePolynomial
    ring
  rw [he]
  positivity

theorem separation_original_small_corner_0 :
    0 < (69 / 100 : ℝ) * ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - (0 / 1 : ℝ)) +
      (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - (0 / 1 : ℝ)))) +
      (1 - (69 / 100 : ℝ)) * (57 / 100 : ℝ) - (27 / 20 : ℝ) * (1 - (0 / 1 : ℝ) + (0 / 1 : ℝ) * (873036429 / 1000000000 : ℝ)) := by norm_num

theorem separation_original_small_corner_1 :
    0 < (69 / 100 : ℝ) * ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - (1 / 1 : ℝ)) +
      (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - (1 / 1 : ℝ)))) +
      (1 - (69 / 100 : ℝ)) * (57 / 100 : ℝ) - (27 / 20 : ℝ) * (1 - (1 / 1 : ℝ) + (1 / 1 : ℝ) * (873036429 / 1000000000 : ℝ)) := by norm_num

theorem separation_original_small_corner_2 :
    0 < (1 / 1 : ℝ) * ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - (0 / 1 : ℝ)) +
      (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - (0 / 1 : ℝ)))) +
      (1 - (1 / 1 : ℝ)) * (57 / 100 : ℝ) - (27 / 20 : ℝ) * (1 - (0 / 1 : ℝ) + (0 / 1 : ℝ) * (996916139 / 1000000000 : ℝ)) := by norm_num

theorem separation_original_small_corner_3 :
    0 < (1 / 1 : ℝ) * ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - (1 / 1 : ℝ)) +
      (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - (1 / 1 : ℝ)))) +
      (1 - (1 / 1 : ℝ)) * (57 / 100 : ℝ) - (27 / 20 : ℝ) * (1 - (1 / 1 : ℝ) + (1 / 1 : ℝ) * (996916139 / 1000000000 : ℝ)) := by norm_num

end HlawkaSchatten.AboveExponent.UpperRay
