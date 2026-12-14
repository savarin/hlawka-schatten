/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.AlignedLabels
public import HlawkaSchatten.AboveExponent.Reduction.LengthDriftCoercivity

/-!
# Actual negative-column budgets and length equations

The denominators are actual positive pair heads. These identities bind
the scalar column tests to the same sharp vectors and their own lengths.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem grad_pos (p x : ℝ) (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

private theorem grad_neg (p x : ℝ) (hx : x < 0) : powerGradient p x = -|x| ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  field_simp [(Y.input_pos i).ne']

private theorem angular_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    sharpReciprocal p * stationarityTotal Y.inputs m ^ (p - 1) +
      (2 - sharpReciprocal p) * (∑ j, |Y.inputUnit j m| ^ (p - 1)) =
      2 * Y.pairUnit i m ^ (p - 1) := by
  have hsta (j : Fin 3) :
      (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit j m) +
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) =
      (∑ r, powerGradient p (Y.pairUnit r m)) - powerGradient p (Y.pairUnit j m) := by
    have h := Y.stationarity hp j m
    change (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit j m) =
      powerGradient p (Y.pairUnit (projectionNext j) m) +
        powerGradient p (Y.pairUnit (projectionPrev j) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at h
    rw [sum_cyclic (fun r => powerGradient p (Y.pairUnit r m)) j]
    linear_combination h
  have hsgn (j : Fin 3) : powerGradient p (Y.inputUnit j m) =
      if j = i then -|Y.inputUnit j m| ^ (p - 1) else |Y.inputUnit j m| ^ (p - 1) := by
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl]
      exact grad_neg p _ (div_neg_of_neg_of_pos hD.1 (Y.input_pos i))
    · have hjpos : 0 < Y.inputUnit j m := div_pos (hD.2 j hji) (Y.input_pos j)
      rw [if_neg hji, grad_pos p _ hjpos, abs_of_pos hjpos]
  have hsignsum : (∑ j, powerGradient p (Y.inputUnit j m)) -
      2 * powerGradient p (Y.inputUnit i m) = ∑ j, |Y.inputUnit j m| ^ (p - 1) := by
    fin_cases i <;> simp only [Fin.sum_univ_three, hsgn] <;> norm_num <;> ring
  have hlin : (2 - sharpReciprocal p) *
        ((∑ j, powerGradient p (Y.inputUnit j m)) - 2 * powerGradient p (Y.inputUnit i m)) +
      sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) =
      2 * powerGradient p (Y.pairUnit i m) := by
    have h0 := hsta 0
    have h1 := hsta 1
    have h2 := hsta 2
    have hi := hsta i
    simp only [Fin.sum_univ_three] at h0 h1 h2 hi ⊢
    nlinarith only [h0, h1, h2, hi]
  have hdom := Y.d_column_dominance hp i m hw hD
  rw [hsignsum, grad_pos p _ hw, grad_pos p _ hdom.1] at hlin
  linarith only [hlin]

/-- Four actual nonnegative angular charges sum to two at the same negative column. -/
theorem SharpTriple.d_column_angular_budget {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    sharpReciprocal p * (stationarityTotal Y.inputs m / Y.pairUnit i m) ^ (p - 1) +
      (2 - sharpReciprocal p) * (∑ j, (|Y.inputUnit j m| / Y.pairUnit i m) ^ (p - 1)) = 2 := by
  have hdom := Y.d_column_dominance hp i m hw hD
  have hd : 0 < Y.pairUnit i m ^ (p - 1) := Real.rpow_pos_of_pos hdom.1 _
  rw [Real.div_rpow hw.le hdom.1.le]
  simp_rw [Real.div_rpow (abs_nonneg _) hdom.1.le]
  rw [← Finset.sum_div]
  have ha := angular_identity hp Y i m hw hD
  convert! congrArg (fun v : ℝ => v / Y.pairUnit i m ^ (p - 1)) ha using 1 <;> field_simp [hd.ne']

/-- Every individual charged ratio is strictly below one at its actual pair-head scale. -/
theorem SharpTriple.d_column_charged_ratios_lt_one {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    sharpReciprocal p * (stationarityTotal Y.inputs m / Y.pairUnit i m) ^ (p - 1) < 1 ∧
      ∀ j, (2 - sharpReciprocal p) * (|Y.inputUnit j m| / Y.pairUnit i m) ^ (p - 1) < 1 := by
  have hdom := Y.d_column_dominance hp i m hw hD
  have hd : 0 < Y.pairUnit i m ^ (p - 1) := Real.rpow_pos_of_pos hdom.1 _
  constructor
  · rw [Real.div_rpow hw.le hdom.1.le, ← mul_div_assoc]
    exact (div_lt_one hd).mpr hdom.2.1
  · intro j
    rw [Real.div_rpow (abs_nonneg _) hdom.1.le, ← mul_div_assoc]
    exact (div_lt_one hd).mpr (hdom.2.2.1 j)

/-- Both physical pair-length expressions use the same actual input lengths and denominator. -/
theorem SharpTriple.d_column_length_equations {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    lpNorm p (stationarityPair Y.inputs i) =
        stationarityTotal Y.inputs m / Y.pairUnit i m +
          lpNorm p (Y.inputs i) * (|Y.inputUnit i m| / Y.pairUnit i m) ∧
      lpNorm p (stationarityPair Y.inputs i) =
        lpNorm p (Y.inputs (projectionNext i)) *
            (|Y.inputUnit (projectionNext i) m| / Y.pairUnit i m) +
          lpNorm p (Y.inputs (projectionPrev i)) *
            (|Y.inputUnit (projectionPrev i) m| / Y.pairUnit i m) := by
  have hdom := Y.d_column_dominance hp i m hw hD
  have hneg : Y.inputUnit i m < 0 := div_neg_of_neg_of_pos hD.1 (Y.input_pos i)
  have hnxt : 0 < Y.inputUnit (projectionNext i) m :=
    div_pos (hD.2 _ (by fin_cases i <;> decide)) (Y.input_pos _)
  have hprv : 0 < Y.inputUnit (projectionPrev i) m :=
    div_pos (hD.2 _ (by fin_cases i <;> decide)) (Y.input_pos _)
  have hpair : Y.pairUnit i m * lpNorm p (stationarityPair Y.inputs i) =
      stationarityTotal Y.inputs m - Y.inputs i m := by
    unfold SharpTriple.pairUnit
    rw [div_mul_cancel₀ _ (Y.pair_pos i).ne']
    rfl
  have htotal : stationarityTotal Y.inputs m =
      Y.inputs i m + Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
    simpa only [stationarityTotal, Finset.sum_apply] using sum_cyclic (fun j => Y.inputs j m) i
  constructor
  · rw [abs_of_neg hneg]
    have hu := unit_product Y i m
    field_simp [hdom.1.ne']
    nlinarith only [hpair, hu]
  · rw [abs_of_pos hnxt, abs_of_pos hprv]
    have hn := unit_product Y (projectionNext i) m
    have hp' := unit_product Y (projectionPrev i) m
    field_simp [hdom.1.ne']
    nlinarith only [hpair, hn, hp', htotal]

/-- The original .38 rearrangement is available before assigning any column signs. -/
theorem SharpTriple.input_length_drift_38 {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) (Y : SharpTriple p) (i : Fin 3) :
    (19 / 50 : ℝ) * ((∑ j, lpNorm p (Y.inputs j)) - 1 - lpNorm p (Y.inputs i)) <
      lpNorm p (Y.inputs i) := by
  have h := Y.length_drift_coercivity hp hp4 i
  simp only [inputSizeSum, Fin.sum_univ_three] at h ⊢
  linarith only [h]

end HlawkaSchatten.AboveExponent
