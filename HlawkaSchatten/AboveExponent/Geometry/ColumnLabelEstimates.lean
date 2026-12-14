/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnClassification

/-!
# Local estimates for the column-label argument

A nonselected pair in a positive column is below the actual total entry.
A negative column gives a strict two-row dual-power comparison. Absolute
power convexity includes the signed and zero cases of the other pair.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem next_ne (i : Fin 3) : projectionNext i ≠ i := by
  fin_cases i <;> decide

private theorem prev_ne (i : Fin 3) : projectionPrev i ≠ i := by
  fin_cases i <;> decide

private theorem index_cases (i j : Fin 3) :
    j = i ∨ j = projectionNext i ∨ j = projectionPrev i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  rw [ht, sum_cyclic (fun r => Y.inputs r m) i]
  ring

private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  exact pair_entries Y i m

private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']

private theorem gradient_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (powerGradient p) := by
  intro x y hxy
  rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
  exact strictMono_signedPower (sub_pos.mpr hp) hxy

private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    powerGradient p x = |x| ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul]

private theorem gradient_neg_abs (p x : ℝ) (hx : x < 0) :
    powerGradient p x = -|x| ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]

private theorem stationarity_sum {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit i m) +
        powerGradient p (Y.pairUnit i m) +
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) =
      ∑ r, powerGradient p (Y.pairUnit r m) := by
  have h := Y.stationarity hp i m
  change (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit i m) =
    powerGradient p (Y.pairUnit (projectionNext i) m) +
      powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at h
  rw [sum_cyclic (fun r => powerGradient p (Y.pairUnit r m)) i]
  linear_combination h

private theorem input_order_of_pair_order {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i j m : Fin 3) (hB : Y.pairUnit j m ≤ Y.pairUnit i m) :
    Y.inputUnit i m ≤ Y.inputUnit j m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hA : 0 < 2 - sharpReciprocal p := by linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  have hi := stationarity_sum hp Y i m
  have hj := stationarity_sum hp Y j m
  have hF := (gradient_strictMono hp1).monotone hB
  apply (gradient_strictMono hp1).le_iff_le.mp
  by_contra h
  have hdiff : 0 < powerGradient p (Y.inputUnit i m) -
      powerGradient p (Y.inputUnit j m) := sub_pos.mpr (lt_of_not_ge h)
  have hprod := mul_pos hA hdiff
  nlinarith only [hi, hj, hF, hprod]

private theorem pair_upper {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p) (i : Fin 3) :
    lpNorm p (stationarityPair Y.inputs i) ≤
      lpNorm p (Y.inputs (projectionNext i)) + lpNorm p (Y.inputs (projectionPrev i)) := by
  rw [pair_vectors]
  exact lpNorm_add (by linarith [two_lt_criticalExponent.trans hp]) _ _

private theorem pair_ge_min {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m : Fin 3) (a : ℝ) (ha : 0 ≤ a)
    (hmin : ∀ r : Fin 3, a ≤ Y.inputUnit r m) (k : Fin 3) :
    a ≤ Y.pairUnit k m := by
  change a ≤ stationarityPair Y.inputs k m / lpNorm p (stationarityPair Y.inputs k)
  apply (le_div_iff₀ (Y.pair_pos k)).mpr
  calc
    a * lpNorm p (stationarityPair Y.inputs k) ≤
        a * (lpNorm p (Y.inputs (projectionNext k)) +
          lpNorm p (Y.inputs (projectionPrev k))) :=
      mul_le_mul_of_nonneg_left (pair_upper hp Y k) ha
    _ = lpNorm p (Y.inputs (projectionNext k)) * a +
        lpNorm p (Y.inputs (projectionPrev k)) * a := by ring
    _ ≤ lpNorm p (Y.inputs (projectionNext k)) * Y.inputUnit (projectionNext k) m +
        lpNorm p (Y.inputs (projectionPrev k)) * Y.inputUnit (projectionPrev k) m :=
      add_le_add (mul_le_mul_of_nonneg_left (hmin _) (Y.input_pos _).le)
        (mul_le_mul_of_nonneg_left (hmin _) (Y.input_pos _).le)
    _ = stationarityPair Y.inputs k m := by
      rw [unit_product, unit_product, pair_entries]

private theorem min_input_lt_total {p : ℝ} (Y : SharpTriple p) (i m : Fin 3)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hmin : ∀ r : Fin 3, Y.inputUnit i m ≤ Y.inputUnit r m) :
    Y.inputUnit i m < stationarityTotal Y.inputs m := by
  have hS : 1 < ∑ r : Fin 3, lpNorm p (Y.inputs r) := by
    simpa only [Fin.sum_univ_three, inputSizeSum] using Y.input_sum_gt_one
  have hS0 : 0 ≤ ∑ r : Fin 3, lpNorm p (Y.inputs r) := by linarith
  have hmean : Y.inputUnit i m * (∑ r : Fin 3, lpNorm p (Y.inputs r)) ≤
      stationarityTotal Y.inputs m := by
    calc
      _ = ∑ r : Fin 3, lpNorm p (Y.inputs r) * Y.inputUnit i m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ r : Fin 3, lpNorm p (Y.inputs r) * Y.inputUnit r m :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hmin r) (Y.input_pos r).le
      _ = stationarityTotal Y.inputs m := by
        simp only [unit_product, stationarityTotal, Finset.sum_apply]
  by_contra h
  have hlarge : stationarityTotal Y.inputs m ≤ Y.inputUnit i m := le_of_not_gt h
  have hstrict : stationarityTotal Y.inputs m <
      stationarityTotal Y.inputs m * (∑ r : Fin 3, lpNorm p (Y.inputs r)) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hS hw
  have hscaled := mul_le_mul_of_nonneg_right hlarge hS0
  exact (not_lt_of_ge (hscaled.trans hmean)) hstrict

/-- Every nonselected pair in a T column is below the actual total entry. -/
theorem SharpTriple.t_column_nonlabel_pair_lt_total {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i j m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hji : j ≠ i) :
    Y.pairUnit j m < stationarityTotal Y.inputs m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hmin (r : Fin 3) : Y.inputUnit i m ≤ Y.inputUnit r m :=
    input_order_of_pair_order hp Y i r m (hT.2 r)
  have hsmall := min_input_lt_total Y i m hw hmin
  have hpair (r : Fin 3) : Y.inputUnit i m ≤ Y.pairUnit r m :=
    pair_ge_min hp Y m _ hu.le hmin r
  have hN := (gradient_strictMono hp1).monotone (hpair (projectionNext i))
  have hP := (gradient_strictMono hp1).monotone (hpair (projectionPrev i))
  have hsmallG := gradient_strictMono hp1 hsmall
  have hdelta : 0 < 1 - sharpReciprocal p := sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2
  have hcharged := mul_lt_mul_of_pos_left hsmallG hdelta
  have hs := Y.stationarity hp i m
  change (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit i m) =
    powerGradient p (Y.pairUnit (projectionNext i) m) +
      powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at hs
  have hnext : powerGradient p (Y.pairUnit (projectionNext i) m) <
      powerGradient p (stationarityTotal Y.inputs m) := by nlinarith only [hs, hP, hcharged]
  have hprev : powerGradient p (Y.pairUnit (projectionPrev i) m) <
      powerGradient p (stationarityTotal Y.inputs m) := by nlinarith only [hs, hN, hcharged]
  rcases index_cases i j with h | h | h
  · exact (hji h).elim
  · subst j
    exact (gradient_strictMono hp1).lt_iff_lt.mp hnext
  · subst j
    exact (gradient_strictMono hp1).lt_iff_lt.mp hprev

private theorem strict_pair_spread {q a b u v : ℝ} (hq : 1 < q)
    (hsum : a + b = u + v) (ha : a < u) (hb : b < u) :
    |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q := by
  have hva : v < a := by linarith
  have hvu : v < u := hva.trans ha
  have hd : 0 < u - v := sub_pos.mpr hvu
  let θ := (a - v) / (u - v)
  let η := (u - a) / (u - v)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hva) hd
  have hη : 0 < η := div_pos (sub_pos.mpr ha) hd
  have hsumθη : θ + η = 1 := by
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hsumηθ : η + θ = 1 := by linarith
  have ha' : η * v + θ * u = a := by
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hb' : θ * v + η * u = b := by
    have hbe : b = u + v - a := by linarith
    rw [hbe]
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hca := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
    (ne_of_lt hvu) hη hθ hsumηθ
  have hcb := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
    (ne_of_lt hvu) hθ hη hsumθη
  simp only [smul_eq_mul, ha', hb'] at hca hcb
  have he : (η * |v| ^ q + θ * |u| ^ q) +
      (θ * |v| ^ q + η * |u| ^ q) = |u| ^ q + |v| ^ q := by
    calc
      _ = (θ + η) * (|u| ^ q + |v| ^ q) := by ring
      _ = _ := by rw [hsumθη, one_mul]
  exact he ▸ add_lt_add hca hcb

private theorem abs_gradient {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |powerGradient p x| = |x| ^ (p - 1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [gradient_neg_abs p x hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  · subst x
    simp only [powerGradient_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [gradient_pos_abs p x hx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]

private theorem conjugate_product {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1)) = p := by
  field_simp [(sub_pos.mpr hp).ne']

private theorem gradient_dual_power {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |powerGradient p x| ^ (p / (p - 1)) = |x| ^ p := by
  rw [abs_gradient hp, ← Real.rpow_mul (abs_nonneg x), conjugate_product hp]

private theorem charged_dual_power {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (x : ℝ) :
    |A * |x| ^ (p - 1)| ^ (p / (p - 1)) =
      A ^ (p / (p - 1)) * |x| ^ p := by
  rw [abs_mul, abs_of_nonneg hA,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    Real.mul_rpow hA (Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_mul (abs_nonneg x), conjugate_product hp]

/-- A D column gives a strict two-row comparison, including a signed or zero other pair. -/
theorem SharpTriple.d_column_two_row_strict {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i j m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) (hji : j ≠ i) :
    (2 - sharpReciprocal p) ^ (p / (p - 1)) *
        (|Y.inputUnit i m| ^ p + |Y.inputUnit j m| ^ p) <
      |Y.pairUnit i m| ^ p + |Y.pairUnit j m| ^ p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hq : 1 < p / (p - 1) := (lt_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  have hA : 0 < 2 - sharpReciprocal p := by
    linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  have hui : Y.inputUnit i m < 0 := div_neg_of_neg_of_pos hD.1 (Y.input_pos i)
  have huj : 0 < Y.inputUnit j m := div_pos (hD.2 j hji) (Y.input_pos j)
  have hi := stationarity_sum hp Y i m
  have hj := stationarity_sum hp Y j m
  rw [gradient_neg_abs p _ hui] at hi
  rw [gradient_pos_abs p _ huj] at hj
  have he : (2 - sharpReciprocal p) * |Y.inputUnit i m| ^ (p - 1) +
      (2 - sharpReciprocal p) * |Y.inputUnit j m| ^ (p - 1) =
      powerGradient p (Y.pairUnit i m) + -powerGradient p (Y.pairUnit j m) := by
    linear_combination hj - hi
  have hdom := Y.d_column_dominance hp i m hw hD
  have hFi : powerGradient p (Y.pairUnit i m) = Y.pairUnit i m ^ (p - 1) := by
    rw [gradient_pos_abs p _ hdom.1, abs_of_pos hdom.1]
  have hiu : (2 - sharpReciprocal p) * |Y.inputUnit i m| ^ (p - 1) <
      powerGradient p (Y.pairUnit i m) := by rw [hFi]; exact hdom.2.2.1 i
  have hju : (2 - sharpReciprocal p) * |Y.inputUnit j m| ^ (p - 1) <
      powerGradient p (Y.pairUnit i m) := by rw [hFi]; exact hdom.2.2.1 j
  have h := strict_pair_spread hq he hiu hju
  rw [charged_dual_power hp1 hA.le, charged_dual_power hp1 hA.le,
    abs_neg, gradient_dual_power hp1, gradient_dual_power hp1] at h
  nlinarith only [h]

end HlawkaSchatten.AboveExponent
