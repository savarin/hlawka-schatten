/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyLipschitz
public import Mathlib.Tactic.FinCases

/-!
# The original matched centered-entropy defect

Three genuine vector differences are matched to the same selected input.
The remaining input uses the original value bound; no sign or rank is assumed.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem entropy_match_core {p : ℝ} (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (a b c w : Fin 3 → ℝ) (hw : w = a + b + c) :
    |centeredEntropyNorm p a + centeredEntropyNorm p b + centeredEntropyNorm p c +
        centeredEntropyNorm p w - (centeredEntropyNorm p (w - a) +
          centeredEntropyNorm p (w - b) + centeredEntropyNorm p (w - c))| ≤
      ((107 / 50 : ℝ) + 39 * p / 20) * lpNorm p a := by
  have hp0 : 0 < p := by linarith only [hp.1]
  let L : ℝ := (13 / 20 : ℝ) * p + 53 / 100
  have hba : b - (w - c) = -a := by
    rw [hw]
    ext i
    change b i - ((a i + b i + c i) - c i) = -a i
    ring
  have hca : c - (w - b) = -a := by
    rw [hw]
    ext i
    change c i - ((a i + b i + c i) - b i) = -a i
    ring
  have hwa : w - (w - a) = a := by
    ext i
    change w i - (w i - a i) = a i
    ring
  have ha := centeredEntropyNorm_abs_le hp0 a
  have hb := centeredEntropyNorm_lipschitz hp b (w - c)
  have hc := centeredEntropyNorm_lipschitz hp c (w - b)
  have hww := centeredEntropyNorm_lipschitz hp w (w - a)
  rw [hba, lpNorm_neg] at hb
  rw [hca, lpNorm_neg] at hc
  rw [hwa] at hww
  have htri : |centeredEntropyNorm p a +
      (centeredEntropyNorm p b - centeredEntropyNorm p (w - c)) +
      (centeredEntropyNorm p c - centeredEntropyNorm p (w - b)) +
      (centeredEntropyNorm p w - centeredEntropyNorm p (w - a))| ≤
      |centeredEntropyNorm p a| + |centeredEntropyNorm p b - centeredEntropyNorm p (w - c)| +
      |centeredEntropyNorm p c - centeredEntropyNorm p (w - b)| +
      |centeredEntropyNorm p w - centeredEntropyNorm p (w - a)| := by
    calc
      _ ≤ |centeredEntropyNorm p a + (centeredEntropyNorm p b - centeredEntropyNorm p (w - c)) +
          (centeredEntropyNorm p c - centeredEntropyNorm p (w - b))| +
          |centeredEntropyNorm p w - centeredEntropyNorm p (w - a)| := abs_add_le _ _
      _ ≤ (|centeredEntropyNorm p a + (centeredEntropyNorm p b - centeredEntropyNorm p (w - c))| +
          |centeredEntropyNorm p c - centeredEntropyNorm p (w - b)|) +
          |centeredEntropyNorm p w - centeredEntropyNorm p (w - a)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  have he : centeredEntropyNorm p a + centeredEntropyNorm p b + centeredEntropyNorm p c +
      centeredEntropyNorm p w - (centeredEntropyNorm p (w - a) + centeredEntropyNorm p (w - b) +
        centeredEntropyNorm p (w - c)) = centeredEntropyNorm p a +
        (centeredEntropyNorm p b - centeredEntropyNorm p (w - c)) +
        (centeredEntropyNorm p c - centeredEntropyNorm p (w - b)) +
        (centeredEntropyNorm p w - centeredEntropyNorm p (w - a)) := by ring
  rw [he]
  nlinarith only [htri, ha, hb, hc, hww]

/-- The same selected input pays every matched defect, including all zero inputs. -/
theorem centeredEntropyNorm_matched_defect {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (x : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    |(∑ j, centeredEntropyNorm p (x j)) + centeredEntropyNorm p (stationarityTotal x) -
      ∑ j, centeredEntropyNorm p (stationarityPair x j)| ≤
      ((107 / 50 : ℝ) + 39 * p / 20) * lpNorm p (x i) := by
  have hsum (a b c : Fin 3) (hs : a = 0 ∧ b = 1 ∧ c = 2 ∨
      a = 1 ∧ b = 0 ∧ c = 2 ∨ a = 2 ∧ b = 0 ∧ c = 1) :
      stationarityTotal x = x a + x b + x c := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals ext k
    all_goals simp only [stationarityTotal, Fin.sum_univ_three, Pi.add_apply]
    all_goals ring
  fin_cases i
  · have hc := entropy_match_core hp (x 0) (x 1) (x 2) (stationarityTotal x)
      (hsum 0 1 2 (by simp))
    convert! hc using 1 <;> simp only [Fin.sum_univ_three, stationarityPair]
  · have hc := entropy_match_core hp (x 1) (x 0) (x 2) (stationarityTotal x)
      (hsum 1 0 2 (by simp))
    convert! hc using 1 <;> simp only [Fin.sum_univ_three, stationarityPair]
    all_goals congr 1 <;> ring
  · have hc := entropy_match_core hp (x 2) (x 0) (x 1) (stationarityTotal x)
      (hsum 2 0 1 (by simp))
    convert! hc using 1 <;> simp only [Fin.sum_univ_three, stationarityPair]
    all_goals congr 1 <;> ring

end HlawkaSchatten.AboveExponent
