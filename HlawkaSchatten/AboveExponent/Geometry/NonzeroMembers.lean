/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.RowHessian

/-!
# No zero scalar member at a nonzero zero of the supporting form

Quartet exchange carries four positive member coefficients and three
pair-partition coefficients. It does not preserve their original labels.
This module does not assert that an actual column is nonzero.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology

private noncomputable def coefficientForm (p c : ℝ) (a b r : Fin 3 → ℝ) : ℝ :=
  (∑ i, a i * |r i| ^ p) + c * |scalarTotal r| ^ p -
    ∑ i, b i * |scalarPair r i| ^ p

private noncomputable def coefficientSlope (p c : ℝ) (a b r h : Fin 3 → ℝ) : ℝ :=
  (∑ i, a i * powerGradient p (r i) * h i) +
    c * powerGradient p (scalarTotal r) * scalarTotal h -
      ∑ i, b i * powerGradient p (scalarPair r i) * scalarPair h i

private noncomputable def coefficientHessian (p c : ℝ) (a b r h : Fin 3 → ℝ) : ℝ :=
  (∑ i, a i * |r i| ^ (p - 2) * (h i) ^ 2) +
    c * |scalarTotal r| ^ (p - 2) * (scalarTotal h) ^ 2 -
      ∑ i, b i * |scalarPair r i| ^ (p - 2) * (scalarPair h i) ^ 2

private theorem scalarTotal_permute (σ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) :
    scalarTotal (r ∘ σ) = scalarTotal r := Equiv.sum_comp σ r

private theorem scalarPair_permute (σ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) (i : Fin 3) :
    scalarPair (r ∘ σ) i = scalarPair r (σ i) := by
  simp only [scalarPair, scalarTotal_permute, Function.comp_apply]

private theorem coefficientSlope_permute (p c : ℝ) (a b r h : Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    coefficientSlope p c (a ∘ σ) (b ∘ σ) (r ∘ σ) (h ∘ σ) =
      coefficientSlope p c a b r h := by
  have hi := Equiv.sum_comp σ (fun i => a i * powerGradient p (r i) * h i)
  have hj := Equiv.sum_comp σ (fun i => b i * powerGradient p (scalarPair r i) * scalarPair h i)
  simp only [coefficientSlope, scalarTotal_permute, scalarPair_permute, Function.comp_apply]
  rw [hi, hj]

private theorem coefficientHessian_permute (p c : ℝ) (a b r h : Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    coefficientHessian p c (a ∘ σ) (b ∘ σ) (r ∘ σ) (h ∘ σ) =
      coefficientHessian p c a b r h := by
  have hi := Equiv.sum_comp σ (fun i => a i * |r i| ^ (p - 2) * (h i) ^ 2)
  have hj := Equiv.sum_comp σ
    (fun i => b i * |scalarPair r i| ^ (p - 2) * (scalarPair h i) ^ 2)
  simp only [coefficientHessian, scalarTotal_permute, scalarPair_permute, Function.comp_apply]
  rw [hi, hj]

private theorem permuted_conditions (p c : ℝ) (a b r : Fin 3 → ℝ)
    (hg : ∀ h, coefficientSlope p c a b r h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b r h) (σ : Equiv.Perm (Fin 3)) :
    (∀ h, coefficientSlope p c (a ∘ σ) (b ∘ σ) (r ∘ σ) h = 0) ∧
      ∀ h, 0 ≤ coefficientHessian p c (a ∘ σ) (b ∘ σ) (r ∘ σ) h := by
  have he (h : Fin 3 → ℝ) : ((h ∘ σ.symm) ∘ σ) = h := by funext i; simp
  constructor
  · intro h
    have hh := coefficientSlope_permute p c a b r (h ∘ σ.symm) σ
    rw [he] at hh
    exact hh.trans (hg _)
  · intro h
    have hh := coefficientHessian_permute p c a b r (h ∘ σ.symm) σ
    rw [he] at hh
    rw [hh]
    exact hq _

private theorem total_exchange_first (r : Fin 3 → ℝ) :
    scalarTotal ![-scalarTotal r, r 1, r 2] = -r 0 := by
  simp [scalarTotal, Fin.sum_univ_three]
  ring

private theorem pair_exchange_first (r : Fin 3 → ℝ) (i : Fin 3) :
    scalarPair ![-scalarTotal r, r 1, r 2] i =
      ![scalarPair r 0, -scalarPair r 2, -scalarPair r 1] i := by
  fin_cases i <;> simp [scalarPair, scalarTotal, Fin.sum_univ_three] <;> ring

private theorem total_exchange_second (r : Fin 3 → ℝ) :
    scalarTotal ![r 0, -scalarTotal r, r 2] = -r 1 := by
  simp [scalarTotal, Fin.sum_univ_three]
  ring

private theorem pair_exchange_second (r : Fin 3 → ℝ) (i : Fin 3) :
    scalarPair ![r 0, -scalarTotal r, r 2] i =
      ![-scalarPair r 2, scalarPair r 1, -scalarPair r 0] i := by
  fin_cases i <;> simp [scalarPair, scalarTotal, Fin.sum_univ_three] <;> ring

/-- The positive member coefficients and negative pair partitions are carried exactly. -/
private theorem coefficientForm_exchange_first (p c : ℝ) (a b r : Fin 3 → ℝ) :
    coefficientForm p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
      ![-scalarTotal r, r 1, r 2] = coefficientForm p c a b r := by
  simp [coefficientForm, Fin.sum_univ_three, total_exchange_first, pair_exchange_first, abs_neg]
  ring

private theorem coefficientSlope_exchange_first (p c : ℝ) (a b r h : Fin 3 → ℝ) :
    coefficientSlope p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
      ![-scalarTotal r, r 1, r 2] h =
        coefficientSlope p c a b r ![-scalarTotal h, h 1, h 2] := by
  simp [coefficientSlope, Fin.sum_univ_three, total_exchange_first,
    pair_exchange_first, powerGradient_neg]
  ring

private theorem coefficientHessian_exchange_first (p c : ℝ) (a b r h : Fin 3 → ℝ) :
    coefficientHessian p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
      ![-scalarTotal r, r 1, r 2] h =
        coefficientHessian p c a b r ![-scalarTotal h, h 1, h 2] := by
  simp [coefficientHessian, Fin.sum_univ_three, total_exchange_first,
    pair_exchange_first, abs_neg]
  ring

private theorem coefficientSlope_exchange_second (p c : ℝ) (a b r h : Fin 3 → ℝ) :
    coefficientSlope p (a 1) ![a 0, c, a 2] ![b 2, b 1, b 0]
      ![r 0, -scalarTotal r, r 2] h =
        coefficientSlope p c a b r ![h 0, -scalarTotal h, h 2] := by
  simp [coefficientSlope, Fin.sum_univ_three, total_exchange_second,
    pair_exchange_second, powerGradient_neg]
  ring

private theorem coefficientHessian_exchange_second (p c : ℝ) (a b r h : Fin 3 → ℝ) :
    coefficientHessian p (a 1) ![a 0, c, a 2] ![b 2, b 1, b 0]
      ![r 0, -scalarTotal r, r 2] h =
        coefficientHessian p c a b r ![h 0, -scalarTotal h, h 2] := by
  simp [coefficientHessian, Fin.sum_univ_three, total_exchange_second,
    pair_exchange_second, abs_neg]
  ring

private theorem exchange_first_conditions (p c : ℝ) (a b r : Fin 3 → ℝ)
    (hg : ∀ h, coefficientSlope p c a b r h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b r h) :
    (∀ h, coefficientSlope p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
      ![-scalarTotal r, r 1, r 2] h = 0) ∧
    ∀ h, 0 ≤ coefficientHessian p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
      ![-scalarTotal r, r 1, r 2] h := by
  constructor
  · intro h; rw [coefficientSlope_exchange_first]; exact hg _
  · intro h; rw [coefficientHessian_exchange_first]; exact hq _

private theorem exchange_second_conditions (p c : ℝ) (a b r : Fin 3 → ℝ)
    (hg : ∀ h, coefficientSlope p c a b r h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b r h) :
    (∀ h, coefficientSlope p (a 1) ![a 0, c, a 2] ![b 2, b 1, b 0]
      ![r 0, -scalarTotal r, r 2] h = 0) ∧
    ∀ h, 0 ≤ coefficientHessian p (a 1) ![a 0, c, a 2] ![b 2, b 1, b 0]
      ![r 0, -scalarTotal r, r 2] h := by
  constructor
  · intro h; rw [coefficientSlope_exchange_second]; exact hg _
  · intro h; rw [coefficientHessian_exchange_second]; exact hq _

private theorem same_sign_last_impossible {p c u v : ℝ} (hp : 2 < p)
    (a b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i)
    (huv : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0))
    (hg : ∀ h, coefficientSlope p c a b ![u, v, 0] h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b ![u, v, 0] h) : False := by
  have hp2 : p - 2 ≠ 0 := by linarith
  have hg₃ := hg ![0, 0, 1]
  have hq₃ := hq ![0, 0, 1]
  simp [coefficientSlope, scalarPair, scalarTotal, Fin.sum_univ_three,
    powerGradient, hp2] at hg₃
  simp [coefficientHessian, scalarPair, scalarTotal, Fin.sum_univ_three, hp2] at hq₃
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hU := Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt hu)) (p - 2)
    have hV := Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt hv)) (p - 2)
    have hpos₁ := mul_pos (mul_pos (hb 0) hu) hV
    have hpos₂ := mul_pos (mul_pos (hb 1) hv) hU
    nlinarith [mul_nonneg (by linarith : 0 ≤ u + v) (sub_nonneg.mpr hq₃)]
  · have hU := Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hu)) (p - 2)
    have hV := Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hv)) (p - 2)
    have hneg₁ := mul_neg_of_pos_of_neg (mul_pos (hb 0) hV) hu
    have hneg₂ := mul_neg_of_pos_of_neg (mul_pos (hb 1) hU) hv
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : u + v ≤ 0) (sub_nonneg.mpr hq₃)]

private theorem single_last_impossible {p c u : ℝ} (hp : 2 < p)
    (a b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) (hu : u ≠ 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b ![u, 0, 0] h) : False := by
  have hp2 : p - 2 ≠ 0 := by linarith
  have hU := Real.rpow_pos_of_pos (abs_pos.mpr hu) (p - 2)
  have hh := hq ![0, 1, -1]
  simp [coefficientHessian, scalarPair, scalarTotal, Fin.sum_univ_three, hp2] at hh
  nlinarith [mul_pos (hb 1) hU, mul_pos (hb 2) hU]

private theorem opposite_last_impossible {p c u v : ℝ} (hp : 2 < p)
    (a b : Fin 3 → ℝ) (_hc : 0 < c) (_ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : 0 < u) (hv : v < 0)
    (hg : ∀ h, coefficientSlope p c a b ![u, v, 0] h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b ![u, v, 0] h) : False := by
  rcases lt_trichotomy (u + v) 0 with hs | hs | hs
  · have hh :
        (∀ h, coefficientSlope p (a 1) ![a 0, c, a 2] ![b 2, b 1, b 0]
          ![u, -(u + v), 0] h = 0) ∧
        ∀ h, 0 ≤ coefficientHessian p (a 1) ![a 0, c, a 2] ![b 2, b 1, b 0]
          ![u, -(u + v), 0] h := by
      simpa [scalarTotal, Fin.sum_univ_three] using
        exchange_second_conditions p c a b ![u, v, 0] hg hq
    apply same_sign_last_impossible hp ![a 0, c, a 2] ![b 2, b 1, b 0]
      (fun i => by fin_cases i <;> simpa using hb _) (Or.inl ⟨hu, neg_pos.mpr hs⟩)
      hh.1 hh.2
  · have hU := Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt hu)) (p - 2)
    have hV := Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hv)) (p - 2)
    have hp2 : p - 2 ≠ 0 := by linarith
    have hh := hq ![0, 0, 1]
    simp [coefficientHessian, scalarPair, scalarTotal, Fin.sum_univ_three, hs, hp2] at hh
    nlinarith [mul_pos (hb 0) hV, mul_pos (hb 1) hU,
      mul_pos (hb 0) hU, mul_pos (hb 1) hV]
  · have hh :
        (∀ h, coefficientSlope p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
          ![-(u + v), v, 0] h = 0) ∧
        ∀ h, 0 ≤ coefficientHessian p (a 0) ![c, a 1, a 2] ![b 0, b 2, b 1]
          ![-(u + v), v, 0] h := by
      simpa [scalarTotal, Fin.sum_univ_three] using
        exchange_first_conditions p c a b ![u, v, 0] hg hq
    apply same_sign_last_impossible hp ![c, a 1, a 2] ![b 0, b 2, b 1]
      (fun i => by fin_cases i <;> simpa using hb _) (Or.inr ⟨neg_neg_of_pos hs, hv⟩)
      hh.1 hh.2

private theorem zero_last_impossible {p c u v : ℝ} (hp : 2 < p)
    (a b : Fin 3 → ℝ) (hc : 0 < c) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hr : (![u, v, 0] : Fin 3 → ℝ) ≠ 0)
    (hg : ∀ h, coefficientSlope p c a b ![u, v, 0] h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b ![u, v, 0] h) : False := by
  by_cases hu : u = 0
  · subst u
    have hv : v ≠ 0 := by intro hv; subst v; exact hr (by ext i; fin_cases i <;> rfl)
    have h := permuted_conditions p c a b ![0, v, 0] hg hq (Equiv.swap 0 1)
    have he : ((![0, v, 0] : Fin 3 → ℝ) ∘ Equiv.swap 0 1) = ![v, 0, 0] := by
      ext i; fin_cases i <;> norm_num [Function.comp_def, Equiv.swap_apply_def]
    rw [he] at h
    exact single_last_impossible hp (a ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
      (fun i => hb _) hv h.2
  · by_cases hv : v = 0
    · subst v; exact single_last_impossible hp a b hb hu hq
    · rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
      · exact same_sign_last_impossible hp a b hb (Or.inr ⟨hu, hv⟩) hg hq
      · have h := permuted_conditions p c a b ![u, v, 0] hg hq (Equiv.swap 0 1)
        have he : ((![u, v, 0] : Fin 3 → ℝ) ∘ Equiv.swap 0 1) = ![v, u, 0] := by
          ext i; fin_cases i <;> norm_num [Function.comp_def, Equiv.swap_apply_def]
        rw [he] at h
        exact opposite_last_impossible hp (a ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
          hc (fun i => ha _) (fun i => hb _) hv hu h.1 h.2
      · exact opposite_last_impossible hp a b hc ha hb hu hv hg hq
      · exact same_sign_last_impossible hp a b hb (Or.inl ⟨hu, hv⟩) hg hq

private theorem coefficient_entries_ne_zero {p c : ℝ} (hp : 2 < p)
    (a b r : Fin 3 → ℝ) (hc : 0 < c) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hr : r ≠ 0) (hg : ∀ h, coefficientSlope p c a b r h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b r h) : ∀ i, r i ≠ 0 := by
  intro i hi
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i 2
  have h := permuted_conditions p c a b r hg hq σ
  have he : (r ∘ σ) = ![r (σ 0), r (σ 1), 0] := by
    ext j
    fin_cases j <;> simp [Function.comp_apply, σ, hi]
  have hne : (r ∘ σ) ≠ 0 := by
    intro hz
    apply hr
    ext j
    have hh := congrFun hz (σ.symm j)
    simpa using hh
  rw [he] at h hne
  exact zero_last_impossible hp (a ∘ σ) (b ∘ σ) hc (fun j => ha _) (fun j => hb _)
    hne h.1 h.2

private theorem coefficient_members_ne_zero {p c : ℝ} (hp : 2 < p)
    (a b r : Fin 3 → ℝ) (hc : 0 < c) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hr : r ≠ 0) (hg : ∀ h, coefficientSlope p c a b r h = 0)
    (hq : ∀ h, 0 ≤ coefficientHessian p c a b r h) :
    (∀ i, r i ≠ 0) ∧ scalarTotal r ≠ 0 := by
  refine ⟨coefficient_entries_ne_zero hp a b r hc ha hb hr hg hq, ?_⟩
  intro ht
  have h := exchange_first_conditions p c a b r hg hq
  have hne : (![-scalarTotal r, r 1, r 2] : Fin 3 → ℝ) ≠ 0 := by
    intro hz
    apply hr
    have h₁ : r 1 = 0 := by simpa using congrFun hz 1
    have h₂ : r 2 = 0 := by simpa using congrFun hz 2
    have h₀ : r 0 = 0 := by simpa [scalarTotal, Fin.sum_univ_three, h₁, h₂] using ht
    ext i; fin_cases i <;> simp [h₀, h₁, h₂]
  have hbad := coefficient_entries_ne_zero hp ![c, a 1, a 2] ![b 0, b 2, b 1]
    ![-scalarTotal r, r 1, r 2] (ha 0)
    (fun i => by fin_cases i <;> simp [hc, ha])
    (fun i => by fin_cases i <;> simp [hb]) hne h.1 h.2 0
  exact hbad (by simp [ht])

/-- A nonzero zero row has no vanishing scalar member of its zero-sum quartet. -/
theorem rowForm_nonzero_members_of_zero {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell2 : ell < 2) (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X))
    (hrow : ∀ s : Fin 3 → ℝ, 0 ≤ rowForm p ell X s)
    (r : Fin 3 → ℝ) (hzero : rowForm p ell X r = 0) (hr : r ≠ 0) :
    (∀ i : Fin 3, r i ≠ 0) ∧ scalarTotal r ≠ 0 := by
  let a : Fin 3 → ℝ := fun i => (2 - ell) / lpNorm p (X i) ^ (p - 1)
  let b : Fin 3 → ℝ := fun i => (lpNorm p (stationarityPair X i) ^ (p - 1))⁻¹
  let c : ℝ := ell / lpNorm p (stationarityTotal X) ^ (p - 1)
  have ha : ∀ i, 0 < a i := fun i => div_pos (by linarith) (Real.rpow_pos_of_pos (hx i) _)
  have hb' : ∀ i, 0 < b i := fun i => inv_pos.mpr (Real.rpow_pos_of_pos (hb i) _)
  have hc : 0 < c := div_pos hell0 (Real.rpow_pos_of_pos hw _)
  have hs (h : Fin 3 → ℝ) : coefficientSlope p c a b r h = rowSlope p ell X r h := by
    simp only [coefficientSlope, rowSlope, a, b, c, Fin.sum_univ_three, div_eq_mul_inv]
    ring
  have hq (h : Fin 3 → ℝ) :
      coefficientHessian p c a b r h = rowHessianForm p ell X r h := by
    simp only [coefficientHessian, rowHessianForm, a, b, c, Fin.sum_univ_three, div_eq_mul_inv]
    ring
  have hg (h : Fin 3 → ℝ) : coefficientSlope p c a b r h = 0 := by
    have hmin : IsLocalMin (fun t : ℝ => rowForm p ell X (r + t • h)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      simpa only [zero_smul, add_zero, hzero] using hrow (r + t • h)
    have hd := hasDerivAt_rowForm_line (ell := ell) hp X hx hb hw r h 0
    have he : p * rowSlope p ell X r h = 0 := by
      simpa only [zero_smul, add_zero] using hmin.hasDerivAt_eq_zero hd
    rw [hs]
    exact (mul_eq_zero.mp he).resolve_left (by linarith)
  apply coefficient_members_ne_zero hp a b r hc ha hb' hr hg
  intro h
  rw [hq]
  exact rowHessianForm_nonneg_of_zero hp X hx hb hw r hrow hzero h

end HlawkaSchatten.AboveExponent.Geometry
