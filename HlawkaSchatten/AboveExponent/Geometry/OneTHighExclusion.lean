/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.OneTHighPhysicalCharges
public import HlawkaSchatten.AboveExponent.Geometry.OneTRowContradiction
public import HlawkaSchatten.AboveExponent.Geometry.OneTActualCoupling
public import HlawkaSchatten.AboveExponent.Geometry.OneTScalarIdentity
public import HlawkaSchatten.AboveExponent.Geometry.DColumnQuantitative
public import HlawkaSchatten.AboveExponent.Calculus.OneTAngularDeficit

/-!
# Excluding one actual T column on the original high interval

Every scalar, charge, finite-table and cost input is derived from the
same actual sharp triple. Only the original oriented T,D,D column hypotheses remain.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.HighFinal

private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i k : Fin 3) :
    stationarityPair Y.inputs i k =
      Y.inputs (projectionNext i) k + Y.inputs (projectionPrev i) k := by
  have ht : stationarityTotal Y.inputs k = ∑ r, Y.inputs r k := by
    simp only [stationarityTotal, Finset.sum_apply]
  change stationarityTotal Y.inputs k - Y.inputs i k = _
  rw [ht]
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem pair_unit_linear {p : ℝ} (Y : SharpTriple p) (i k : Fin 3) :
    lpNorm p (stationarityPair Y.inputs i) * Y.pairUnit i k =
      lpNorm p (Y.inputs (projectionNext i)) * Y.inputUnit (projectionNext i) k +
      lpNorm p (Y.inputs (projectionPrev i)) * Y.inputUnit (projectionPrev i) k := by
  unfold SharpTriple.pairUnit SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.pair_pos i).ne',
    mul_div_cancel₀ _ (Y.input_pos (projectionNext i)).ne',
    mul_div_cancel₀ _ (Y.input_pos (projectionPrev i)).ne', pair_entries]

/-- No actual sharp triple has exactly the original oriented one-T pattern on CLOSED[3,17/4]. -/
theorem SharpTriple.no_one_t_high {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → Y.IsDColumn m m) : False := by
  let s := p - 1
  let ell := sharpReciprocal p
  let alpha := (2 - ell) ^ (1 / s)
  let eta := ell ^ (1 / s)
  let c := alpha / eta
  let V := eta * stationarityTotal Y.inputs k
  let x := Y.pairUnit (projectionNext k) k / V
  let g := Y.pairUnit (projectionPrev k) k / V
  let z := alpha * Y.inputUnit k k / V
  let t := alpha * Y.inputUnit (projectionPrev k) k / V
  let t' := alpha * Y.inputUnit (projectionNext k) k / V
  let a := lpNorm p (Y.inputs (projectionNext k))
  let b := lpNorm p (Y.inputs (projectionPrev k))
  let m := lpNorm p (Y.inputs k)
  let P := alpha * lpNorm p (stationarityPair Y.inputs (projectionNext k))
  let Q := alpha * lpNorm p (stationarityPair Y.inputs (projectionPrev k))
  let d := b + m - P
  let d' := a + m - Q
  let L := ell ^ (p / (p - 1))
  let Delta := (2 - ell) ^ (p / (p - 1)) + L - 2
  let J := fun i : Fin 3 => (alpha * lpNorm p (stationarityPair Y.inputs i)) ^ s /
    (c ^ (s / (s - 1)) + lpNorm p (Y.inputs i) ^ (s / (s - 1))) ^ (s - 1)
  have hs : 2 ≤ s := by dsimp only [s]; linarith only [hp3]
  have hl := sharpReciprocal_pos_and_lt_one hp
  have halpha : 0 < alpha := Real.rpow_pos_of_pos (by dsimp only [ell]; linarith only [hl.2]) _
  have heta : 0 < eta := Real.rpow_pos_of_pos hl.1 _
  have hV : 0 < V := mul_pos heta (hw k)
  have hnext : projectionNext (projectionNext k) = projectionPrev k := by fin_cases k <;> decide
  have hprev : projectionPrev (projectionPrev k) = projectionNext k := by fin_cases k <;> decide
  have hnp : projectionNext (projectionPrev k) = k := by fin_cases k <;> decide
  have hpn : projectionPrev (projectionNext k) = k := by fin_cases k <;> decide
  have hneN : projectionNext k ≠ k := by fin_cases k <;> decide
  have hneP : projectionPrev k ≠ k := by fin_cases k <;> decide
  have hmodel := Y.one_t_response_model hp k hw hT hD
  change (0 < x ∧ x < 1 ∧ x < t ∧ positiveColumnResponse s x t =
      alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k) ∧
    (0 < g ∧ g < 1 ∧ g < t' ∧ positiveColumnResponse s g t' =
      alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k) ∧
    0 < z ∧ z < x ∧ z < g ∧ x ^ s + g ^ s = 1 + z ^ s at hmodel
  rcases hmodel with ⟨hx, hg, hz, hzx, hzg, hangular⟩
  have hd : 0 ≤ d := by
    have hh := Y.d_column_scaled_pair_deficit hp (projectionNext k) (projectionNext k)
      (hw _) (hD _ hneN)
    rw [hnext, hpn] at hh
    change 0 ≤ b + m - P
    linarith only [hh]
  have hd' : 0 ≤ d' := by
    have hh := Y.d_column_scaled_pair_deficit hp (projectionPrev k) (projectionPrev k)
      (hw _) (hD _ hneP)
    rw [hnp, hprev] at hh
    change 0 ≤ a + m - Q
    linarith only [hh]
  have hgeom : m * (x - z) = b * (t - x) + d * x := by
    have heq := pair_unit_linear Y (projectionNext k) k
    rw [hnext, hpn] at heq
    have hPx : P * x = b * t + m * z := by
      dsimp only [P, x, b, t, m, z]
      field_simp [hV.ne']
      linear_combination heq
    dsimp only [d]
    nlinarith only [hPx]
  have hgeom' : m * (g - z) = a * (t' - g) + d' * g := by
    have heq := pair_unit_linear Y (projectionPrev k) k
    rw [hnp, hprev] at heq
    have hQg : Q * g = a * t' + m * z := by
      dsimp only [Q, g, a, t', m, z]
      field_simp [hV.ne']
      linear_combination heq
    dsimp only [d']
    nlinarith only [hQg]
  have hdef := Y.d_column_quantitative_pair_deficit hp (projectionNext k) (projectionNext k)
    (hw _) (hD _ hneN)
  have hdef' := Y.d_column_quantitative_pair_deficit hp (projectionPrev k) (projectionPrev k)
    (hw _) (hD _ hneP)
  rw [hnext, hpn] at hdef
  rw [hnp, hprev] at hdef'
  change min m a * J (projectionPrev k) / s ≤ m + a - Q at hdef'
  rw [min_comm m a, add_comm m a] at hdef'
  have hJ (i : Fin 3) : 0 ≤ J i := by
    dsimp only [J]
    exact div_nonneg
      (Real.rpow_nonneg (mul_nonneg halpha.le (Y.pair_pos i).le) _)
      (Real.rpow_nonneg (add_nonneg
        (Real.rpow_nonneg (div_pos halpha heta).le _)
        (Real.rpow_nonneg (Y.input_pos i).le _)) _)
  have hcouple := Y.one_t_actual_coupled_lower hp hp3 k (hw k) hT
  have hangularLower := oneT_angular_reciprocal_lower hs hx.1.le hg.1.le
    ⟨hz.le, hzx.le.trans hx.2.1.le⟩ hangular
  have hjoint : 2 / ((3 : ℝ) ^ (s - 1) * (1 + 2 * z ^ 2 / 3)) ≤
      J (projectionNext k) + J (projectionPrev k) := hangularLower.trans hcouple
  have hcost := Y.one_t_cost_identity hp k (hw k) hT
  change m * (L * (1 - z) - Delta) =
      b * (L * (t - alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k) +
        (1 - L) * (1 - alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k) + Delta) + d +
      a * (L * (t' - alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k) +
        (1 - L) * (1 - alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k) + Delta) + d' at hcost
  rw [← hx.2.2.2, ← hg.2.2.2] at hcost
  obtain ⟨row, hlo, hhi⟩ := oneT_high_row_cover hp3 hp4
  have hcharge := oneT_high_physical_charge_bounds hp hp3 hp4 row hlo hhi
  exact oneT_row_contradiction row hs hhi ⟨hx.1.le, hx.2.1.le⟩ ⟨hg.1.le, hg.2.1.le⟩
    hz.le hzx.le hzg.le hx.2.2.1.le hg.2.2.1.le hangular (Y.input_pos _).le (Y.input_pos _).le
    (Y.input_pos _) hd hd' (hJ _) (hJ _) hgeom hgeom' hdef hdef' hjoint
    (Real.rpow_pos_of_pos hl.1 _) hcharge.1 hcharge.2 hcost

end HlawkaSchatten.AboveExponent
