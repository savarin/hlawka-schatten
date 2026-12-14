/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.SharpOrientation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Actual column signs and their possible labels

The total is explicitly oriented positive. The scalar pair entries remain
signed. A maximal positive-column label may have ties; no bijection of
the three columns with the three input labels is asserted here.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.inputUnit {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) : ℝ :=
  Y.inputs i m / lpNorm p (Y.inputs i)

noncomputable def SharpTriple.pairUnit {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) : ℝ :=
  stationarityPair Y.inputs i m / lpNorm p (stationarityPair Y.inputs i)

def SharpTriple.IsDColumn {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) : Prop :=
  Y.inputs i m < 0 ∧ ∀ j : Fin 3, j ≠ i → 0 < Y.inputs j m

def SharpTriple.IsTColumn {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) : Prop :=
  (∀ j : Fin 3, 0 < Y.inputs j m) ∧ ∀ j : Fin 3, Y.pairUnit j m ≤ Y.pairUnit i m

def SharpTriple.HasColumnLabel {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) : Prop :=
  Y.IsDColumn i m ∨ Y.IsTColumn i m

private theorem next_next (i : Fin 3) : projectionNext (projectionNext i) = projectionPrev i := by
  fin_cases i <;> decide

private theorem prev_prev (i : Fin 3) : projectionPrev (projectionPrev i) = projectionNext i := by
  fin_cases i <;> decide

private theorem next_prev (i : Fin 3) : projectionNext (projectionPrev i) = i := by
  fin_cases i <;> decide

private theorem prev_next (i : Fin 3) : projectionPrev (projectionNext i) = i := by
  fin_cases i <;> decide

private theorem next_ne (i : Fin 3) : projectionNext i ≠ i := by
  fin_cases i <;> decide

private theorem prev_ne (i : Fin 3) : projectionPrev i ≠ i := by
  fin_cases i <;> decide

private theorem index_cases (i j : Fin 3) :
    j = i ∨ j = projectionNext i ∨ j = projectionPrev i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem total_entries (X : Fin 3 → Fin 3 → ℝ) (i m : Fin 3) :
    stationarityTotal X m = X i m + X (projectionNext i) m + X (projectionPrev i) m := by
  fin_cases i <;>
    simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem pair_entries (X : Fin 3 → Fin 3 → ℝ) (i m : Fin 3) :
    stationarityPair X i m = X (projectionNext i) m + X (projectionPrev i) m := by
  change stationarityTotal X m - X i m = _
  rw [total_entries X i m]
  ring

private theorem gradient_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (powerGradient p) := by
  intro x y hxy
  rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
  exact strictMono_signedPower (sub_pos.mpr hp) hxy

private theorem gradient_nonneg (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ powerGradient p x :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hx

private theorem gradient_nonpos (p : ℝ) {x : ℝ} (hx : x ≤ 0) :
    powerGradient p x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx

private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    powerGradient p x = |x| ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul]

private theorem gradient_neg_abs (p x : ℝ) (hx : x < 0) :
    powerGradient p x = -|x| ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]

private theorem gradient_pos_rpow (p x : ℝ) (hx : 0 < x) :
    powerGradient p x = x ^ (p - 1) := by
  rw [gradient_pos_abs p x hx, abs_of_pos hx]

private theorem gradient_abs (p x : ℝ) : powerGradient p |x| = |powerGradient p x| := by
  simp only [powerGradient, abs_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (p - 2))]

private theorem gradient_div_pos (p x : ℝ) {c : ℝ} (hc : 0 < c) :
    powerGradient p (x / c) = (c ^ (p - 1))⁻¹ * powerGradient p x := by
  have hpow : 0 < c ^ (p - 1) := Real.rpow_pos_of_pos hc _
  have h := powerGradient_mul_of_pos p (x / c) hc
  rw [mul_div_cancel₀ _ hc.ne'] at h
  calc
    powerGradient p (x / c) = ((c ^ (p - 1))⁻¹ * c ^ (p - 1)) *
        powerGradient p (x / c) := by rw [inv_mul_cancel₀ hpow.ne', one_mul]
    _ = (c ^ (p - 1))⁻¹ * (c ^ (p - 1) * powerGradient p (x / c)) := by ring
    _ = (c ^ (p - 1))⁻¹ * powerGradient p x := by rw [← h]

private theorem input_abs_scaled {p : ℝ} (Y : SharpTriple p) (A : ℝ) (i m : Fin 3) :
    A * |Y.inputUnit i m| ^ (p - 1) =
      A / lpNorm p (Y.inputs i) ^ (p - 1) * |Y.inputs i m| ^ (p - 1) := by
  unfold SharpTriple.inputUnit
  rw [abs_div, abs_of_pos (Y.input_pos i),
    Real.div_rpow (abs_nonneg _) (Y.input_pos i).le (p - 1)]
  ring

private theorem coefficient_stationarity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) / lpNorm p (Y.inputs i) ^ (p - 1) *
        powerGradient p (Y.inputs i m) +
      sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) =
        powerGradient p (Y.pairUnit (projectionNext i) m) +
          powerGradient p (Y.pairUnit (projectionPrev i) m) := by
  have h := Y.stationarity hp i m
  rw [gradient_div_pos p _ (Y.input_pos i)] at h
  change (2 - sharpReciprocal p) *
      ((lpNorm p (Y.inputs i) ^ (p - 1))⁻¹ * powerGradient p (Y.inputs i m)) =
    powerGradient p (Y.pairUnit (projectionNext i) m) +
      powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at h
  simp only [div_eq_mul_inv]
  linear_combination h

private theorem actual_vertex_bound {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) :
    (lpNorm p (stationarityPair Y.inputs (projectionNext i)) ^ (p - 1))⁻¹ +
        (lpNorm p (stationarityPair Y.inputs (projectionPrev i)) ^ (p - 1))⁻¹ ≤
      (2 - sharpReciprocal p) / lpNorm p (Y.inputs i) ^ (p - 1) + sharpReciprocal p := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hcost (a b c : Fin 4 → ℝ) : pairSizeSum (lpNorm p) a b c ≤
      (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) a b c +
        sharpReciprocal p * lpNorm p (a + b + c) :=
    cost_bound_of_fin_three hp1 hl.1 hl.2 (sharpReciprocal_cost_fin_three hp1) a b c
  have hw : 0 < lpNorm p (stationarityTotal Y.inputs) := by rw [Y.total_one]; norm_num
  have h := rowForm_vertex_cost_bound hp2 hcost Y.inputs Y.cost_eq
    Y.input_pos Y.pair_pos hw i
  simpa only [Y.total_one, Real.one_rpow, div_one] using h

private theorem weighted_gradient_upper {p a b u v : ℝ} (hp : 1 < p)
    (hb : 0 < b) (hba : b ≤ a) (huv : u < v) (hv : 0 ≤ v) :
    b * powerGradient p u < a * powerGradient p v :=
  (mul_lt_mul_of_pos_left (gradient_strictMono hp huv) hb).trans_le
    (mul_le_mul_of_nonneg_right hba (gradient_nonneg p hv))

private theorem weighted_gradient_lower {p a b u v : ℝ} (hp : 1 < p)
    (hb : 0 < b) (hba : b ≤ a) (huv : u < v) (hu : u ≤ 0) :
    a * powerGradient p u < b * powerGradient p v :=
  (mul_le_mul_of_nonpos_right hba (gradient_nonpos p hu)).trans_lt
    (mul_lt_mul_of_pos_left (gradient_strictMono hp huv) hb)

private theorem weighted_power_strict {s A L B C t a b : ℝ} (hs : 1 < s)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCA : C ≤ A) (hBC : B + C ≤ A + L) :
    B * (t + a) ^ s + C * (t + b) ^ s < A * (t + a + b) ^ s + L * t ^ s := by
  have hd : 0 < a + b := add_pos ha hb
  have hab : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self hd.ne']
  have hba : b / (a + b) + a / (a + b) = 1 := by simpa only [add_comm] using hab
  have hne : t ≠ t + a + b := ne_of_lt (by linarith)
  have hT : 0 ≤ t + a + b := by positivity
  have h1 := (strictConvexOn_rpow hs).2 ht.le hT hne (div_pos hb hd) (div_pos ha hd) hba
  have h2 := (strictConvexOn_rpow hs).2 ht.le hT hne (div_pos ha hd) (div_pos hb hd) hab
  have he1 : b / (a + b) * t + a / (a + b) * (t + a + b) = t + a := by
    field_simp [hd.ne']
    ring
  have he2 : a / (a + b) * t + b / (a + b) * (t + a + b) = t + b := by
    field_simp [hd.ne']
    ring
  simp only [smul_eq_mul, he1] at h1
  simp only [smul_eq_mul, he2] at h2
  have hsum := add_lt_add (mul_lt_mul_of_pos_left h1 hB) (mul_lt_mul_of_pos_left h2 hC)
  let U := (a * B + b * C) / (a + b)
  have hU : U ≤ A := by
    apply (div_le_iff₀ hd).mpr
    calc
      a * B + b * C ≤ a * A + b * A :=
        add_le_add (mul_le_mul_of_nonneg_left hBA ha.le) (mul_le_mul_of_nonneg_left hCA hb.le)
      _ = A * (a + b) := by ring
  have hid : B * (b / (a + b) * t ^ s + a / (a + b) * (t + a + b) ^ s) +
      C * (a / (a + b) * t ^ s + b / (a + b) * (t + a + b) ^ s) =
        U * ((t + a + b) ^ s - t ^ s) + (B + C) * t ^ s := by
    dsimp only [U]
    field_simp [hd.ne']
    ring
  rw [hid] at hsum
  have hdiff : 0 ≤ (t + a + b) ^ s - t ^ s := sub_nonneg.mpr
    (Real.rpow_le_rpow ht.le (by linarith) (by linarith))
  have hbound := add_le_add (mul_le_mul_of_nonneg_right hU hdiff)
    (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg ht.le s))
  calc
    _ < U * ((t + a + b) ^ s - t ^ s) + (B + C) * t ^ s := hsum
    _ ≤ A * ((t + a + b) ^ s - t ^ s) + (A + L) * t ^ s := hbound
    _ = _ := by ring

private theorem no_two_complements {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m k : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hn : Y.inputs (projectionNext k) m < 0)
    (hpv : Y.inputs (projectionPrev k) m < 0) : False := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  let t := stationarityTotal Y.inputs m
  let a := -Y.inputs (projectionNext k) m
  let b := -Y.inputs (projectionPrev k) m
  let A := (2 - sharpReciprocal p) / lpNorm p (Y.inputs k) ^ (p - 1)
  let B := (lpNorm p (stationarityPair Y.inputs (projectionNext k)) ^ (p - 1))⁻¹
  let C := (lpNorm p (stationarityPair Y.inputs (projectionPrev k)) ^ (p - 1))⁻¹
  have ht : 0 < t := hw
  have ha : 0 < a := neg_pos.mpr hn
  have hb : 0 < b := neg_pos.mpr hpv
  have hB : 0 < B := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hC : 0 < C := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hBA : B ≤ A := (Y.pair_weight_bounds hp k).1
  have hCA : C ≤ A := (Y.pair_weight_bounds hp k).2
  have hBC : B + C ≤ A + sharpReciprocal p := actual_vertex_bound hp Y k
  have hr : Y.inputs k m = t + a + b := by
    have h := total_entries Y.inputs k m
    dsimp only [t, a, b]
    linarith only [h]
  have hPN : stationarityPair Y.inputs (projectionNext k) m = t + a := by
    change stationarityTotal Y.inputs m - Y.inputs (projectionNext k) m = _
    dsimp only [t, a]
    ring
  have hPP : stationarityPair Y.inputs (projectionPrev k) m = t + b := by
    change stationarityTotal Y.inputs m - Y.inputs (projectionPrev k) m = _
    dsimp only [t, b]
    ring
  have hstat := coefficient_stationarity hp Y k m
  unfold SharpTriple.pairUnit at hstat
  rw [gradient_div_pos p _ (Y.pair_pos (projectionNext k)),
    gradient_div_pos p _ (Y.pair_pos (projectionPrev k))] at hstat
  change A * powerGradient p (Y.inputs k m) + sharpReciprocal p * powerGradient p t =
    B * powerGradient p (stationarityPair Y.inputs (projectionNext k) m) +
      C * powerGradient p (stationarityPair Y.inputs (projectionPrev k) m) at hstat
  rw [hr, hPN, hPP, gradient_pos_rpow p (t + a + b) (by positivity),
    gradient_pos_rpow p t ht, gradient_pos_rpow p (t + a) (by positivity),
    gradient_pos_rpow p (t + b) (by positivity)] at hstat
  have hstrict := weighted_power_strict (s := p - 1) (A := A) (L := sharpReciprocal p)
    (by linarith) ht ha hb hB hC hBA hCA hBC
  linarith only [hstat, hstrict]

/-- A positive actual total cannot have two distinct negative input entries. -/
theorem SharpTriple.not_two_negative_entries {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (i j : Fin 3) (hij : i ≠ j) :
    ¬ (Y.inputs i m < 0 ∧ Y.inputs j m < 0) := by
  rintro ⟨hi, hj⟩
  rcases index_cases i j with hji | hjn | hjp
  · exact hij hji.symm
  · subst j
    apply no_two_complements hp Y m (projectionPrev i) hw
    · simpa only [next_prev] using hi
    · simpa only [prev_prev] using hj
  · subst j
    apply no_two_complements hp Y m (projectionNext i) hw
    · simpa only [next_next] using hj
    · simpa only [prev_next] using hi

private theorem d_algebra (Q0 Q1 Q2 W F0 F1 F2 : ℝ)
    (he0 : -Q0 = F1 + F2 - W) (he1 : Q1 = F2 + F0 - W) (he2 : Q2 = F0 + F1 - W)
    (h1l : -Q0 < F1) (h2l : -Q0 < F2) (h1u : F1 < Q2) (_h2u : F2 < Q1)
    (hown : -Q1 < F1 ∨ -Q2 < F2) :
    W < F0 ∧ Q0 < F0 ∧ Q1 < F0 ∧ Q2 < F0 ∧ |F1| < F0 ∧ |F2| < F0 := by
  have h0 : Q0 < F0 := by rcases hown with h | h <;> linarith
  have h1 : Q1 < F0 := by linarith
  have h2 : Q2 < F0 := by linarith
  refine ⟨by linarith, h0, h1, h2, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- In a D column the assigned pair dominates every input and both other signed pairs. -/
theorem SharpTriple.d_column_dominance {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    0 < Y.pairUnit i m ∧
      sharpReciprocal p * (stationarityTotal Y.inputs m) ^ (p - 1) <
        Y.pairUnit i m ^ (p - 1) ∧
      (∀ j : Fin 3, (2 - sharpReciprocal p) * |Y.inputUnit j m| ^ (p - 1) <
        Y.pairUnit i m ^ (p - 1)) ∧
      ∀ j : Fin 3, j ≠ i → |Y.pairUnit j m| < Y.pairUnit i m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  let x := Y.inputs i m
  let y := Y.inputs (projectionNext i) m
  let z := Y.inputs (projectionPrev i) m
  let w := stationarityTotal Y.inputs m
  let A := 2 - sharpReciprocal p
  let Ai := A / lpNorm p (Y.inputs i) ^ (p - 1)
  let Aj := A / lpNorm p (Y.inputs (projectionNext i)) ^ (p - 1)
  let Ak := A / lpNorm p (Y.inputs (projectionPrev i)) ^ (p - 1)
  let BN := (lpNorm p (stationarityPair Y.inputs (projectionNext i)) ^ (p - 1))⁻¹
  let BP := (lpNorm p (stationarityPair Y.inputs (projectionPrev i)) ^ (p - 1))⁻¹
  let Q0 := Ai * |x| ^ (p - 1)
  let Q1 := Aj * |y| ^ (p - 1)
  let Q2 := Ak * |z| ^ (p - 1)
  let W := sharpReciprocal p * w ^ (p - 1)
  let F0 := powerGradient p (Y.pairUnit i m)
  let F1 := powerGradient p (Y.pairUnit (projectionNext i) m)
  let F2 := powerGradient p (Y.pairUnit (projectionPrev i) m)
  have hx : x < 0 := hD.1
  have hy : 0 < y := hD.2 _ (next_ne i)
  have hz : 0 < z := hD.2 _ (prev_ne i)
  have hsum : w = x + y + z := total_entries Y.inputs i m
  have hBN : 0 < BN := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hBP : 0 < BP := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hBNi : BN ≤ Ai := (Y.pair_weight_bounds hp i).1
  have hBPi : BP ≤ Ai := (Y.pair_weight_bounds hp i).2
  have hBNk : BN ≤ Ak := by
    have h := (Y.pair_weight_bounds hp (projectionPrev i)).2
    simpa only [prev_prev] using h
  have hBPj : BP ≤ Aj := by
    have h := (Y.pair_weight_bounds hp (projectionNext i)).1
    simpa only [next_next] using h
  have hPN : stationarityPair Y.inputs (projectionNext i) m = x + z := by
    rw [pair_entries, next_next, prev_next]
    dsimp only [x, z]
    ring
  have hPP : stationarityPair Y.inputs (projectionPrev i) m = x + y := by
    dsimp only [x, y]
    rw [pair_entries, next_prev, prev_prev]
  have hF1 : F1 = BN * powerGradient p (x + z) := by
    dsimp only [F1, SharpTriple.pairUnit]
    rw [gradient_div_pos p _ (Y.pair_pos (projectionNext i)), hPN]
  have hF2 : F2 = BP * powerGradient p (x + y) := by
    dsimp only [F2, SharpTriple.pairUnit]
    rw [gradient_div_pos p _ (Y.pair_pos (projectionPrev i)), hPP]
  have h1l : -Q0 < F1 := by
    rw [hF1]
    have h := weighted_gradient_lower hp1 hBN hBNi (by linarith : x < x + z) hx.le
    rw [gradient_neg_abs p x hx] at h
    dsimp only [Q0]
    nlinarith only [h]
  have h2l : -Q0 < F2 := by
    rw [hF2]
    have h := weighted_gradient_lower hp1 hBP hBPi (by linarith : x < x + y) hx.le
    rw [gradient_neg_abs p x hx] at h
    dsimp only [Q0]
    nlinarith only [h]
  have h1u : F1 < Q2 := by
    rw [hF1]
    have h := weighted_gradient_upper hp1 hBN hBNk (by linarith : x + z < z) hz.le
    rw [gradient_pos_abs p z hz] at h
    exact h
  have h2u : F2 < Q1 := by
    rw [hF2]
    have h := weighted_gradient_upper hp1 hBP hBPj (by linarith : x + y < y) hy.le
    rw [gradient_pos_abs p y hy] at h
    exact h
  have hown : -Q1 < F1 ∨ -Q2 < F2 := by
    rcases le_total Ak Aj with hkj | hjk
    · left
      rw [hF1]
      have h := weighted_gradient_lower hp1 hBN (hBNk.trans hkj)
        (by linarith [hw] : -y < x + z) (by linarith : -y ≤ 0)
      rw [powerGradient_neg, gradient_pos_abs p y hy] at h
      dsimp only [Q1]
      nlinarith only [h]
    · right
      rw [hF2]
      have h := weighted_gradient_lower hp1 hBP (hBPj.trans hjk)
        (by linarith [hw] : -z < x + y) (by linarith : -z ≤ 0)
      rw [powerGradient_neg, gradient_pos_abs p z hz] at h
      dsimp only [Q2]
      nlinarith only [h]
  have e0 := coefficient_stationarity hp Y i m
  change Ai * powerGradient p x + sharpReciprocal p * powerGradient p w = F1 + F2 at e0
  rw [gradient_neg_abs p x hx, gradient_pos_rpow p w hw] at e0
  have he0 : -Q0 = F1 + F2 - W := by
    dsimp only [Q0, W]
    nlinarith only [e0]
  have e1 := coefficient_stationarity hp Y (projectionNext i) m
  simp only [next_next, prev_next] at e1
  change Aj * powerGradient p y + sharpReciprocal p * powerGradient p w = F2 + F0 at e1
  rw [gradient_pos_abs p y hy, gradient_pos_rpow p w hw] at e1
  have he1 : Q1 = F2 + F0 - W := by
    dsimp only [Q1, W]
    linarith only [e1]
  have e2 := coefficient_stationarity hp Y (projectionPrev i) m
  simp only [next_prev, prev_prev] at e2
  change Ak * powerGradient p z + sharpReciprocal p * powerGradient p w = F0 + F1 at e2
  rw [gradient_pos_abs p z hz, gradient_pos_rpow p w hw] at e2
  have he2 : Q2 = F0 + F1 - W := by
    dsimp only [Q2, W]
    linarith only [e2]
  have hdom := d_algebra Q0 Q1 Q2 W F0 F1 F2 he0 he1 he2 h1l h2l h1u h2u hown
  have hhead : 0 < Y.pairUnit i m := by
    unfold SharpTriple.pairUnit
    apply div_pos _ (Y.pair_pos i)
    rw [pair_entries]
    exact add_pos hy hz
  have hF0 : F0 = Y.pairUnit i m ^ (p - 1) := gradient_pos_rpow p _ hhead
  refine ⟨hhead, ?_, ?_, ?_⟩
  · rw [← hF0]
    exact hdom.1
  · intro j
    rw [input_abs_scaled, ← hF0]
    rcases index_cases i j with hji | hjn | hjp
    · subst j
      exact hdom.2.1
    · subst j
      exact hdom.2.2.1
    · subst j
      exact hdom.2.2.2.1
  · intro j hji
    rcases index_cases i j with h | h | h
    · exact (hji h).elim
    · subst j
      apply (gradient_strictMono hp1).lt_iff_lt.mp
      rw [gradient_abs]
      exact hdom.2.2.2.2.1
    · subst j
      apply (gradient_strictMono hp1).lt_iff_lt.mp
      rw [gradient_abs]
      exact hdom.2.2.2.2.2

/-- Nonzero actual inputs leave a single-negative or an all-positive maximal-pair case. -/
theorem SharpTriple.column_has_label {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m) :
    ∃ i : Fin 3, Y.HasColumnLabel i m := by
  classical
  have hn := (Y.scalar_members_ne_zero hp).1
  by_cases hneg : ∃ i : Fin 3, Y.inputs i m < 0
  · obtain ⟨i, hi⟩ := hneg
    refine ⟨i, Or.inl ⟨hi, ?_⟩⟩
    intro j hji
    rcases lt_or_gt_of_ne (hn j m) with hj | hj
    · exact (Y.not_two_negative_entries hp m hw i j hji.symm ⟨hi, hj⟩).elim
    · exact hj
  · have hpos (j : Fin 3) : 0 < Y.inputs j m := by
      rcases lt_or_gt_of_ne (hn j m) with hj | hj
      · exact (hneg ⟨j, hj⟩).elim
      · exact hj
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j : Fin 3 => Y.pairUnit j m)
      Finset.univ_nonempty
    exact ⟨i, Or.inr ⟨hpos, fun j => hi j (Finset.mem_univ j)⟩⟩

/-- Labels can be selected with maximal absolute pair heads, without claiming a bijection. -/
theorem SharpTriple.exists_column_labels {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m) :
    ∃ label : Fin 3 → Fin 3, ∀ m : Fin 3,
      Y.HasColumnLabel (label m) m ∧
        0 < Y.pairUnit (label m) m ∧
        ∀ j : Fin 3, |Y.pairUnit j m| ≤ Y.pairUnit (label m) m := by
  classical
  have hchoose (m : Fin 3) : ∃ i : Fin 3, Y.HasColumnLabel i m ∧ 0 < Y.pairUnit i m ∧
      ∀ j : Fin 3, |Y.pairUnit j m| ≤ Y.pairUnit i m := by
    obtain ⟨i, hi⟩ := Y.column_has_label hp m (hw m)
    rcases hi with hD | hT
    · have h := Y.d_column_dominance hp i m (hw m) hD
      refine ⟨i, Or.inl hD, h.1, ?_⟩
      intro j
      by_cases hji : j = i
      · subst j
        exact (abs_of_pos h.1).le
      · exact (h.2.2.2 j hji).le
    · have hpair (j : Fin 3) : 0 < Y.pairUnit j m := by
        unfold SharpTriple.pairUnit
        apply div_pos _ (Y.pair_pos j)
        rw [pair_entries]
        exact add_pos (hT.1 _) (hT.1 _)
      refine ⟨i, Or.inr hT, hpair i, ?_⟩
      intro j
      rw [abs_of_pos (hpair j)]
      exact hT.2 j
  let label (m : Fin 3) := Classical.choose (hchoose m)
  exact ⟨label, fun m => Classical.choose_spec (hchoose m)⟩

end HlawkaSchatten.AboveExponent
