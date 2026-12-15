/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualThetaGeometry
/-! # Exact actual Q5 balances for the selected most negative pair -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem entry_actual_theta_selected_balances {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (m i k : Fin 3) (him : i ≠ m) (hkm : k ≠ m) (hik : i ≠ k)
    (hw : 0 < stationarityTotal X.inputs m) (hhead : 0 < X.pairUnit m m)
    (hu : 0 < X.inputUnit k m) (hneg : X.pairUnit i m < 0)
    (horder : X.pairUnit i m ≤ X.pairUnit k m)
    (hcounter : (119 / 100 : ℝ) * stationarityTotal X.inputs m < -X.inputUnit m m) :
    let ell := sharpReciprocal p
    let A := 2 - ell
    let d := -X.inputUnit m m
    let w := stationarityTotal X.inputs m
    let z := -X.pairUnit i m
    let u := X.inputUnit k m
    let c := (X.pairUnit m m) ^ (p - 1)
    let P := lpNorm p (stationarityPair X.inputs i)
    A * d ^ (p - 1) ≤ ell * w ^ (p - 1) + 2 * z ^ (p - 1) ∧
      A * u ^ (p - 1) + ell * w ^ (p - 1) + z ^ (p - 1) = c ∧
      z * P + u * lpNorm p (X.inputs k) = lpNorm p (X.inputs m) * d ∧
      w + z * P ≤ 1 := by
  let ell := sharpReciprocal p
  let A := 2 - ell
  let d := -X.inputUnit m m
  let w := stationarityTotal X.inputs m
  let z := -X.pairUnit i m
  let u := X.inputUnit k m
  let c := (X.pairUnit m m) ^ (p - 1)
  let P := lpNorm p (stationarityPair X.inputs i)
  have hp1 : 1 < p := by linarith only [hp]
  have hdiagneg : X.inputUnit m m < 0 := by linarith only [hw, hcounter]
  have hsum := entry_actual_three_sum (fun j => powerGradient p (X.pairUnit j m)) m i k him hkm hik
  have hstatm := entry_actual_stationarity_all hp X m m
  have hstatk := entry_actual_stationarity_all hp X k m
  rw [hsum, entry_actual_gradient_neg hdiagneg, entry_actual_gradient_neg hneg,
    entry_actual_gradient_pos hw] at hstatm
  rw [hsum, entry_actual_gradient_pos hu, entry_actual_gradient_pos hhead,
    entry_actual_gradient_neg hneg, entry_actual_gradient_pos hw] at hstatk
  have hmin := entry_actual_gradient_monotone hp1 horder
  rw [entry_actual_gradient_neg hneg] at hmin
  have hdiag : A * d ^ (p - 1) ≤ ell * w ^ (p - 1) + 2 * z ^ (p - 1) := by
    dsimp only [A, ell, d, w, z]
    linarith only [hstatm, hmin]
  have hrow : A * u ^ (p - 1) + ell * w ^ (p - 1) + z ^ (p - 1) = c := by
    dsimp only [A, ell, u, w, z, c]
    linarith only [hstatk]
  have hIP := separation_input_pair_identity X i m
  have htotal := entry_actual_total_partition X m i k him hkm hik
  have hbalance : z * P + u * lpNorm p (X.inputs k) = lpNorm p (X.inputs m) * d := by
    dsimp only [z, P, u, d]
    nlinarith only [hIP, htotal]
  have hNI : lpNorm p (X.inputs i) * X.inputUnit i m ≤ 1 := by
    rw [entry_actual_input_normalization]
    exact (le_abs_self _).trans
      ((norm_apply_le_lpNorm (le_of_lt hp1) (X.inputs i) m).trans (X.input_le_one i))
  have hWP : w + z * P ≤ 1 := by
    dsimp only [w, z, P]
    nlinarith only [hIP, hNI]
  exact ⟨hdiag, hrow, hbalance, hWP⟩

theorem entry_actual_theta_pair_reserve {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (m i k : Fin 3) (him : i ≠ m) (hkm : k ≠ m) (hik : i ≠ k) :
    lpNorm p (X.inputs m) + (119 / 500 : ℝ) - lpNorm p (X.inputs k) ≤
      lpNorm p (stationarityPair X.inputs i) := by
  have hcases : (projectionNext i = m ∧ projectionPrev i = k) ∨
      (projectionNext i = k ∧ projectionPrev i = m) := by
    fin_cases m <;> fin_cases i <;> fin_cases k <;> simp_all [projectionNext, projectionPrev]
  have hdiff : lpNorm p (X.inputs m) - lpNorm p (X.inputs k) ≤
      |lpNorm p (X.inputs (projectionNext i)) - lpNorm p (X.inputs (projectionPrev i))| := by
    rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [hn, hp]
      exact le_abs_self _
    · rw [hn, hp]
      have h := neg_le_abs (lpNorm p (X.inputs k) - lpNorm p (X.inputs m))
      linarith only [h]
  have hmax := hdiff.trans (le_max_right (1 - lpNorm p (X.inputs i)) _)
  have hfloor := actual_upper_ray_pair_floor hp X i
  have hexcess := actual_upper_ray_excess_gt hp X
  linarith only [hmax, hfloor, hexcess]

end HlawkaSchatten.AboveExponent.UpperRay
