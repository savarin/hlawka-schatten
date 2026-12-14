/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.OneTGeometry

/-!
# Strict interlacing on the actual single positive column

The direction of interlacing is forced by the two actual negative-column
length deficits and by the least-input order, rather than assumed.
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


private theorem power_deficit_between {q a b u v : ℝ} (hq : 1 < q)
    (hsum : a + b = u + v) (hpow : |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q) :
    min u v < a ∧ a < max u v := by
  have ordered {u v : ℝ} (huv : u ≤ v) (hsum : a + b = u + v)
      (hpow : |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q) : u < a ∧ a < v := by
    constructor
    · by_contra h
      have hau : a ≤ u := le_of_not_gt h
      rcases eq_or_lt_of_le hau with he | he
      · subst a
        have hb : b = v := by linarith only [hsum]
        rw [hb] at hpow
        exact (lt_irrefl _) hpow
      · have hbu : u < b := by linarith only [hsum, he, huv]
        have hbv : v < b := by linarith only [hsum, he]
        have hs : u + v = b + a := by linarith only [hsum]
        have hc := strict_pair_spread hq hs hbu hbv
        nlinarith only [hc, hpow]
    · by_contra h
      have hva : v ≤ a := le_of_not_gt h
      rcases eq_or_lt_of_le hva with he | he
      · subst a
        have hb : b = u := by linarith only [hsum]
        rw [hb] at hpow
        nlinarith only [hpow]
      · have hua : u < a := huv.trans_lt he
        have hc := strict_pair_spread hq hsum.symm hua he
        nlinarith only [hc, hpow]
  rcases le_total u v with huv | hvu
  · simpa only [min_eq_left huv, max_eq_right huv] using ordered huv hsum hpow
  · have hs : a + b = v + u := by linarith only [hsum]
    have hh : |a| ^ q + |b| ^ q < |v| ^ q + |u| ^ q := by linarith only [hpow]
    simpa only [min_eq_right hvu, max_eq_left hvu] using ordered hvu hs hh

/-- The two negative columns force the original strict interlacing on the actual positive column. -/
theorem SharpTriple.one_t_scaled_interlacing {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → Y.IsDColumn m m) :
    ∀ j : Fin 3, j ≠ k →
      (2 - sharpReciprocal p) ^ (1 / (p - 1)) * Y.inputUnit k k < Y.pairUnit j k ∧
        Y.pairUnit j k < sharpReciprocal p ^ (1 / (p - 1)) * stationarityTotal Y.inputs k := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent.trans hp]
  have hs : 0 < p - 1 := sub_pos.mpr hp1
  let l := sharpReciprocal p
  let A := 2 - l
  let alpha := A ^ (1 / (p - 1))
  let eta := l ^ (1 / (p - 1))
  let u := alpha * Y.inputUnit k k
  let v := eta * stationarityTotal Y.inputs k
  let q := p / (p - 1)
  have hl0 : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have halpha : 0 < alpha := Real.rpow_pos_of_pos hA _
  have heta : 0 < eta := Real.rpow_pos_of_pos hl0 _
  have hU : 0 < Y.inputUnit k k := div_pos (hT.1 k) (Y.input_pos k)
  have hrootA : alpha ^ (p - 1) = A := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hrootl : eta ^ (p - 1) = l := by
    dsimp only [eta]
    rw [← Real.rpow_mul hl0.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hpowerA : alpha ^ p = A ^ q := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le]
    congr 1
    dsimp only [q]
    ring
  have hpowerl : eta ^ p = l ^ q := by
    dsimp only [eta]
    rw [← Real.rpow_mul hl0.le]
    congr 1
    dsimp only [q]
    ring
  have hgradU : powerGradient p u = A * powerGradient p (Y.inputUnit k k) := by
    dsimp only [u]
    rw [powerGradient_mul_of_pos p _ halpha, hrootA]
  have hgradV : powerGradient p v = l * powerGradient p (stationarityTotal Y.inputs k) := by
    dsimp only [v]
    rw [powerGradient_mul_of_pos p _ heta, hrootl]
  have hq : 1 < q := (lt_div_iff₀ hs).mpr (by linarith)
  have hsum : powerGradient p (Y.pairUnit (projectionNext k) k) +
        powerGradient p (Y.pairUnit (projectionPrev k) k) = powerGradient p u + powerGradient p v := by
    rw [hgradU, hgradV]
    have hh := Y.stationarity hp k k
    change A * powerGradient p (Y.inputUnit k k) =
      powerGradient p (Y.pairUnit (projectionNext k) k) +
        powerGradient p (Y.pairUnit (projectionPrev k) k) -
        l * powerGradient p (stationarityTotal Y.inputs k) at hh
    linarith only [hh]
  have huq : |powerGradient p u| ^ q = A ^ q * |Y.inputUnit k k| ^ p := by
    rw [gradient_dual_power hp1]
    dsimp only [u]
    rw [abs_mul, abs_of_pos halpha, Real.mul_rpow halpha.le (abs_nonneg _), hpowerA]
  have hvq : |powerGradient p v| ^ q = l ^ q * |stationarityTotal Y.inputs k| ^ p := by
    rw [gradient_dual_power hp1]
    dsimp only [v]
    rw [abs_mul, abs_of_pos heta, Real.mul_rpow heta.le (abs_nonneg _), hpowerl]
  have hpower : |powerGradient p (Y.pairUnit (projectionNext k) k)| ^ q +
        |powerGradient p (Y.pairUnit (projectionPrev k) k)| ^ q <
      |powerGradient p u| ^ q + |powerGradient p v| ^ q := by
    rw [huq, hvq, gradient_dual_power hp1, gradient_dual_power hp1]
    have hh := Y.one_t_cross_power_deficit hp k hw hT hD
    simpa only [A, l, q, add_comm] using hh
  have hboundN := power_deficit_between hq hsum hpower
  have hsumP : powerGradient p (Y.pairUnit (projectionPrev k) k) +
      powerGradient p (Y.pairUnit (projectionNext k) k) = powerGradient p u + powerGradient p v := by
    rw [add_comm]
    exact hsum
  have hpowerP : |powerGradient p (Y.pairUnit (projectionPrev k) k)| ^ q +
        |powerGradient p (Y.pairUnit (projectionNext k) k)| ^ q <
      |powerGradient p u| ^ q + |powerGradient p v| ^ q := by rw [add_comm]; exact hpower
  have hboundP := power_deficit_between hq hsumP hpowerP
  have hmin (j : Fin 3) : Y.inputUnit k k ≤ Y.inputUnit j k :=
    input_order_of_pair_order hp Y k j k (hT.2 j)
  have hmean : (∑ j, lpNorm p (Y.inputs j)) * Y.inputUnit k k ≤ stationarityTotal Y.inputs k := by
    calc
      _ = ∑ j, lpNorm p (Y.inputs j) * Y.inputUnit k k := by rw [Finset.sum_mul]
      _ ≤ ∑ j, lpNorm p (Y.inputs j) * Y.inputUnit j k :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmin j) (Y.input_pos j).le
      _ = _ := by simp only [unit_product, stationarityTotal, Finset.sum_apply]
  have hn := Y.d_column_scaled_pair_deficit hp (projectionNext k) (projectionNext k)
    (hw _) (hD _ (next_ne k))
  have ht := Y.d_column_scaled_pair_deficit hp (projectionPrev k) (projectionPrev k)
    (hw _) (hD _ (prev_ne k))
  have hlength : alpha * (lpNorm p (stationarityPair Y.inputs (projectionNext k)) +
        lpNorm p (stationarityPair Y.inputs (projectionPrev k))) <
      (∑ j, lpNorm p (Y.inputs j)) + lpNorm p (Y.inputs k) := by
    change alpha * lpNorm p (stationarityPair Y.inputs (projectionNext k)) < _ at hn
    change alpha * lpNorm p (stationarityPair Y.inputs (projectionPrev k)) < _ at ht
    fin_cases k <;> simp [projectionNext, projectionPrev, Fin.sum_univ_three] at hn ht ⊢ <;>
      nlinarith only [hn, ht]
  have hpair (j : Fin 3) : lpNorm p (stationarityPair Y.inputs j) * Y.pairUnit j k =
      stationarityTotal Y.inputs k - Y.inputs j k := by
    unfold SharpTriple.pairUnit
    rw [mul_div_cancel₀ _ (Y.pair_pos j).ne']
    rfl
  have htotal : stationarityTotal Y.inputs k =
      Y.inputs k k + Y.inputs (projectionNext k) k + Y.inputs (projectionPrev k) k := by
    simpa only [stationarityTotal, Finset.sum_apply] using sum_cyclic (fun j => Y.inputs j k) k
  have hpairSum : lpNorm p (stationarityPair Y.inputs (projectionNext k)) *
        Y.pairUnit (projectionNext k) k + lpNorm p (stationarityPair Y.inputs (projectionPrev k)) *
        Y.pairUnit (projectionPrev k) k = stationarityTotal Y.inputs k +
          lpNorm p (Y.inputs k) * Y.inputUnit k k := by
    rw [hpair, hpair, unit_product]
    linarith only [htotal]
  have horder : powerGradient p u < powerGradient p v := by
    by_contra h
    have hback : powerGradient p v ≤ powerGradient p u := le_of_not_gt h
    have hbn : Y.pairUnit (projectionNext k) k < u :=
      (gradient_strictMono hp1).lt_iff_lt.mp (by simpa only [max_eq_left hback] using hboundN.2)
    have hbp : Y.pairUnit (projectionPrev k) k < u :=
      (gradient_strictMono hp1).lt_iff_lt.mp (by simpa only [max_eq_left hback] using hboundP.2)
    have hn' := mul_lt_mul_of_pos_left hbn (Y.pair_pos (projectionNext k))
    have hp' := mul_lt_mul_of_pos_left hbp (Y.pair_pos (projectionPrev k))
    have hfirst : stationarityTotal Y.inputs k + lpNorm p (Y.inputs k) * Y.inputUnit k k <
        (lpNorm p (stationarityPair Y.inputs (projectionNext k)) +
          lpNorm p (stationarityPair Y.inputs (projectionPrev k))) * u := by
      nlinarith only [hpairSum, hn', hp']
    have hlast := mul_lt_mul_of_pos_right hlength hU
    dsimp only [u] at hfirst
    nlinarith only [hfirst, hlast, hmean]
  have hbn : u < Y.pairUnit (projectionNext k) k ∧ Y.pairUnit (projectionNext k) k < v := by
    constructor
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [min_eq_left horder.le] using hboundN.1
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [max_eq_right horder.le] using hboundN.2
  have hbp : u < Y.pairUnit (projectionPrev k) k ∧ Y.pairUnit (projectionPrev k) k < v := by
    constructor
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [min_eq_left horder.le] using hboundP.1
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [max_eq_right horder.le] using hboundP.2
  intro j hj
  have hidx : j = projectionNext k ∨ j = projectionPrev k := by
    fin_cases k <;> fin_cases j <;> simp_all [projectionNext, projectionPrev]
  rcases hidx with rfl | rfl
  · exact hbn
  · exact hbp

end HlawkaSchatten.AboveExponent
