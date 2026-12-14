/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.DColumnPhysical

/-!
# Actual pair deficits and the single positive column

The same actual row norms and lengths are used on the two negative
columns and on the positive column. No artificial normalized rows enter.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem gradient_pos (p x : ℝ) (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    powerGradient p x = |x| ^ (p - 1) := by rw [gradient_pos p x hx, abs_of_pos hx]

private theorem gradient_neg_abs (p x : ℝ) (hx : x < 0) :
    powerGradient p x = -|x| ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]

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


private theorem charged_gradient_dual_power {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (x : ℝ) :
    |A * powerGradient p x| ^ (p / (p - 1)) = A ^ (p / (p - 1)) * |x| ^ p := by
  rw [abs_mul, abs_of_nonneg hA, Real.mul_rpow hA (abs_nonneg _), gradient_dual_power hp]

private theorem normalized_power_sum {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : ∑ m : Fin 3, |v m / lpNorm p v| ^ p = 1 := by
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m| ^ p) = lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

private theorem input_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.inputUnit i m| ^ p = 1 := normalized_power_sum hp _ (Y.input_pos i)

private theorem pair_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.pairUnit i m| ^ p = 1 := normalized_power_sum hp _ (Y.pair_pos i)

private theorem total_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) :
    ∑ m : Fin 3, |stationarityTotal Y.inputs m| ^ p = 1 := by
  have h := lpNorm_rpow hp (stationarityTotal Y.inputs)
  rw [Y.total_one, Real.one_rpow] at h
  simpa only [Real.norm_eq_abs] using h.symm

/-- Each actual negative column forces a strict deficit of its scaled pair length. -/
theorem SharpTriple.d_column_scaled_pair_deficit {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    (2 - sharpReciprocal p) ^ (1 / (p - 1)) * lpNorm p (stationarityPair Y.inputs i) <
      lpNorm p (Y.inputs (projectionNext i)) + lpNorm p (Y.inputs (projectionPrev i)) := by
  let A := 2 - sharpReciprocal p
  let alpha := A ^ (1 / (p - 1))
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent.trans hp]
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have halpha : 0 < alpha := Real.rpow_pos_of_pos hA _
  have halphaPow : alpha ^ (p - 1) = A := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hdom := Y.d_column_dominance hp i m hw hD
  have hsmall (j : Fin 3) : alpha * |Y.inputUnit j m| < Y.pairUnit i m := by
    apply (Real.rpow_lt_rpow_iff (mul_nonneg halpha.le (abs_nonneg _)) hdom.1.le hs).mp
    rw [Real.mul_rpow halpha.le (abs_nonneg _), halphaPow]
    exact hdom.2.2.1 j
  have heq := (Y.d_column_length_equations hp i m hw hD).2
  have hn := mul_lt_mul_of_pos_left (hsmall (projectionNext i)) (Y.input_pos (projectionNext i))
  have ht := mul_lt_mul_of_pos_left (hsmall (projectionPrev i)) (Y.input_pos (projectionPrev i))
  change alpha * lpNorm p (stationarityPair Y.inputs i) < _
  apply (mul_lt_mul_iff_left₀ hdom.1).mp
  have he : (alpha * lpNorm p (stationarityPair Y.inputs i)) * Y.pairUnit i m =
      lpNorm p (Y.inputs (projectionNext i)) * (alpha * |Y.inputUnit (projectionNext i) m|) +
        lpNorm p (Y.inputs (projectionPrev i)) * (alpha * |Y.inputUnit (projectionPrev i) m|) := by
    rw [heq]
    field_simp [hdom.1.ne']
    <;> ring
  rw [he]
  nlinarith only [hn, ht]

/-- The actual two negative columns force a strict reversed power comparison on the positive column. -/
theorem SharpTriple.one_t_cross_power_deficit {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → Y.IsDColumn m m) :
    |Y.pairUnit (projectionNext k) k| ^ p + |Y.pairUnit (projectionPrev k) k| ^ p <
      sharpReciprocal p ^ (p / (p - 1)) * |stationarityTotal Y.inputs k| ^ p +
        (2 - sharpReciprocal p) ^ (p / (p - 1)) * |Y.inputUnit k k| ^ p := by
  classical
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith only [hp2]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let l := sharpReciprocal p
  let A := 2 - l
  let q := p / (p - 1)
  let F : Fin 3 → Fin 3 → ℝ := fun j m => powerGradient p (Y.pairUnit j m)
  let Q0 : Fin 3 → ℝ := fun m => l * powerGradient p (stationarityTotal Y.inputs m)
  let Qk : Fin 3 → ℝ := fun m => A * powerGradient p (Y.inputUnit k m)
  let d : Fin 3 → ℝ := fun m =>
    |Y.pairUnit (projectionNext k) m| ^ p + |Y.pairUnit (projectionPrev k) m| ^ p -
      l ^ q * |stationarityTotal Y.inputs m| ^ p - A ^ q * |Y.inputUnit k m| ^ p
  have hl0 : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hl1 : l < 1 := (sharpReciprocal_pos_and_lt_one hp).2
  have hA : 0 < A := by dsimp only [A]; linarith only [hl1]
  have hA1 : 1 < A := by dsimp only [A]; linarith only [hl1]
  have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  have hsta (m : Fin 3) : Q0 m + Qk m = F (projectionNext k) m + F (projectionPrev k) m := by
    have h := Y.stationarity hp k m
    change A * powerGradient p (Y.inputUnit k m) =
      F (projectionNext k) m + F (projectionPrev k) m - Q0 m at h
    dsimp only [Qk]
    linarith only [h]
  have hpositive (m : Fin 3) (hm : m ≠ k) : 0 < d m := by
    have hDm := hD m hm
    have hdom := Y.d_column_dominance hp m m (hw m) hDm
    have huk : 0 < Y.inputUnit k m := div_pos (hDm.2 k (Ne.symm hm)) (Y.input_pos k)
    have hQ0 : Q0 m < F m m := by
      dsimp only [Q0, F, l]
      rw [gradient_pos p _ (hw m), gradient_pos p _ hdom.1]
      exact hdom.2.1
    have hQk : Qk m < F m m := by
      dsimp only [Qk, F, A, l]
      rw [gradient_pos p _ huk, gradient_pos p _ hdom.1]
      simpa only [abs_of_pos huk] using hdom.2.2.1 k
    have hidx : m = projectionNext k ∨ m = projectionPrev k := by
      fin_cases k <;> fin_cases m <;> simp_all [projectionNext, projectionPrev]
    have hspread : |Q0 m| ^ q + |Qk m| ^ q <
        |F (projectionNext k) m| ^ q + |F (projectionPrev k) m| ^ q := by
      rcases hidx with rfl | rfl
      · exact strict_pair_spread hq (hsta (projectionNext k)) hQ0 hQk
      · have heq : Q0 (projectionPrev k) + Qk (projectionPrev k) =
            F (projectionPrev k) (projectionPrev k) + F (projectionNext k) (projectionPrev k) := by
          rw [add_comm (F (projectionPrev k) (projectionPrev k))]
          exact hsta (projectionPrev k)
        simpa only [add_comm] using strict_pair_spread hq heq hQ0 hQk
    dsimp only [Q0, Qk, F, q] at hspread
    rw [charged_gradient_dual_power hp1 hl0.le, charged_gradient_dual_power hp1 hA.le,
      gradient_dual_power hp1, gradient_dual_power hp1] at hspread
    dsimp only [d, q]
    linarith only [hspread]
  have hconst : 2 < l ^ q + A ^ q := by
    have hs : (1 : ℝ) + 1 = A + l := by dsimp only [A]; ring
    have h := strict_pair_spread hq hs hA1 hA1
    norm_num only [abs_one, Real.one_rpow, abs_of_pos hA, abs_of_pos hl0] at h
    linarith only [h]
  have hsum : (∑ m, d m) = 2 - l ^ q - A ^ q := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      pair_power_sum hp0 Y, input_power_sum hp0 Y, total_power_sum hp0 Y, mul_one]
    ring
  have hnonneg : 0 ≤ ∑ m ∈ Finset.univ.erase k, d m :=
    Finset.sum_nonneg fun m hm => (hpositive m (Finset.ne_of_mem_erase hm)).le
  have herase : (∑ m ∈ Finset.univ.erase k, d m) + d k = ∑ m, d m :=
    Finset.sum_erase_add _ _ (Finset.mem_univ k)
  have hlast : d k < 0 := by linarith only [hnonneg, herase, hsum, hconst]
  dsimp only [d, l, A, q] at hlast
  linarith only [hlast]

end HlawkaSchatten.AboveExponent
