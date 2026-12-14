/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.Transposition

/-!
# Inverse pair weights and the actual pair-length floor

The input-to-total norm comparisons remain explicit. The argument uses
the vertex and summed transposition bounds with their original weights;
it does not need scalar-entry signs or coordinate orientation.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem inverse_power_antitone {x y s : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hs : 0 ≤ s) : (y ^ s)⁻¹ ≤ (x ^ s)⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx s)
    (Real.rpow_le_rpow hx.le hxy hs)

private theorem inverse_pair_weight_le {p ell x y N T : ℝ} (hp : 2 < p)
    (_hell0 : 0 < ell) (hell1 : ell < 1) (hx : 0 < x) (hy : 0 < y)
    (hN : 0 < N) (hT : 0 < T) (hNT : N ≤ T)
    (hv : (x ^ (p - 1))⁻¹ + (y ^ (p - 1))⁻¹ ≤
      (2 - ell) / N ^ (p - 1) + ell / T ^ (p - 1))
    (ht : ((x ^ (p - 1))⁻¹ - (y ^ (p - 1))⁻¹) * (y ^ p - x ^ p) ≤
      ((2 - ell) / N ^ (p - 1) - ell / T ^ (p - 1)) * (T ^ p - N ^ p)) :
    (x ^ (p - 1))⁻¹ ≤ (2 - ell) / N ^ (p - 1) := by
  have hs : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hNs : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hN _
  have hTs : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT _
  have ha : (N ^ (p - 1))⁻¹ < (2 - ell) / N ^ (p - 1) := by
    have hA : (1 : ℝ) < 2 - ell := by linarith
    simpa only [one_div] using (div_lt_div_iff_of_pos_right hNs).mpr hA
  have hc : ell / T ^ (p - 1) < (T ^ (p - 1))⁻¹ := by
    simpa only [one_div] using (div_lt_div_iff_of_pos_right hTs).mpr hell1
  have hInv := inverse_power_antitone hN hNT hs.le
  have hac : 0 < (2 - ell) / N ^ (p - 1) - ell / T ^ (p - 1) := by
    linarith only [ha, hc, hInv]
  by_contra hbad
  have hb : (2 - ell) / N ^ (p - 1) < (x ^ (p - 1))⁻¹ := lt_of_not_ge hbad
  have hyb : (y ^ (p - 1))⁻¹ < ell / T ^ (p - 1) := by linarith only [hv, hb]
  have hxN : x < N := by
    by_contra h
    have hNx : N ≤ x := le_of_not_gt h
    have hh := inverse_power_antitone hN hNx hs.le
    exact (not_lt_of_ge hh) (ha.trans hb)
  have hTy : T < y := by
    by_contra h
    have hyT : y ≤ T := le_of_not_gt h
    have hh := inverse_power_antitone hy hyT hs.le
    exact (not_lt_of_ge hh) (hyb.trans hc)
  have hbeta : (2 - ell) / N ^ (p - 1) - ell / T ^ (p - 1) <
      (x ^ (p - 1))⁻¹ - (y ^ (p - 1))⁻¹ := by linarith only [hb, hyb]
  have hxpow := Real.rpow_lt_rpow hx.le hxN hp0
  have hypow := Real.rpow_lt_rpow hT.le hTy hp0
  have hNpow := Real.rpow_le_rpow hN.le hNT hp0.le
  have hgap : T ^ p - N ^ p < y ^ p - x ^ p := by linarith only [hxpow, hypow]
  have hgap0 : 0 < y ^ p - x ^ p := by linarith only [hgap, hNpow]
  have hprod := (mul_le_mul_of_nonneg_left hgap.le hac.le).trans_lt
    (mul_lt_mul_of_pos_right hbeta hgap0)
  exact (not_lt_of_ge ht) hprod

private theorem pair_floor_of_weight {p ell N P : ℝ} (hp : 2 < p)
    (hell1 : ell < 1) (hN : 0 < N) (hP : 0 < P)
    (hw : (P ^ (p - 1))⁻¹ ≤ (2 - ell) / N ^ (p - 1)) :
    N / (2 - ell) ^ (1 / (p - 1)) ≤ P := by
  have hs : 0 < p - 1 := by linarith
  have hA : 0 < 2 - ell := by linarith
  have hNs : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hN _
  have hPs : 0 < P ^ (p - 1) := Real.rpow_pos_of_pos hP _
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ hNs).mp hw) hPs.le
  have he : (P ^ (p - 1))⁻¹ * N ^ (p - 1) * P ^ (p - 1) = N ^ (p - 1) := by
    calc
      _ = ((P ^ (p - 1))⁻¹ * P ^ (p - 1)) * N ^ (p - 1) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hPs.ne', one_mul]
  rw [he] at hm
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hN.le _) hm (one_div_pos.mpr hs).le
  have hNroot : (N ^ (p - 1)) ^ (1 / (p - 1)) = N := by
    rw [← Real.rpow_mul hN.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  have hProot : (P ^ (p - 1)) ^ (1 / (p - 1)) = P := by
    rw [← Real.rpow_mul hP.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  rw [hNroot, Real.mul_rpow hA.le (Real.rpow_nonneg hP.le _), hProot] at hroot
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hA _)).mpr
  nlinarith only [hroot]

private theorem projectionPrev_next (i : Fin 3) : projectionPrev (projectionNext i) = i := by
  fin_cases i <;> decide

private theorem projectionNext_prev (i : Fin 3) : projectionNext (projectionPrev i) = i := by
  fin_cases i <;> decide

/-- Each incident inverse pair weight is bounded by the original input coefficient. -/
theorem rowForm_pair_weight_bound {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell1 : ell < 1)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X))
    (hn : ∀ i, lpNorm p (X i) ≤ lpNorm p (stationarityTotal X)) (k : Fin 3) :
    (lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ ≤
      (2 - ell) / lpNorm p (X k) ^ (p - 1) ∧
    (lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹ ≤
      (2 - ell) / lpNorm p (X k) ^ (p - 1) := by
  have hv := rowForm_vertex_cost_bound hp hcost X heq hx hb hw k
  have ht := rowForm_transposition_cost_bound hp hcost X heq hx hb hw k
  constructor
  · exact inverse_pair_weight_le hp hell0 hell1 (hb _) (hb _) (hx k) hw (hn k) hv ht
  · apply inverse_pair_weight_le hp hell0 hell1 (hb (projectionPrev k))
      (hb (projectionNext k)) (hx k) hw (hn k)
    · simpa only [add_comm] using hv
    · convert ht using 1; ring

/-- The pair opposite an input has the floor from both other actual input lengths. -/
theorem rowForm_pair_length_floor {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell1 : ell < 1)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X))
    (hn : ∀ i, lpNorm p (X i) ≤ lpNorm p (stationarityTotal X)) (i : Fin 3) :
    max (lpNorm p (X (projectionNext i))) (lpNorm p (X (projectionPrev i))) /
      (2 - ell) ^ (1 / (p - 1)) ≤ lpNorm p (stationarityPair X i) := by
  have hnxt := (rowForm_pair_weight_bound hp hell0 hell1 hcost X heq hx hb hw hn
    (projectionNext i)).2
  have hprv := (rowForm_pair_weight_bound hp hell0 hell1 hcost X heq hx hb hw hn
    (projectionPrev i)).1
  rw [projectionPrev_next] at hnxt
  rw [projectionNext_prev] at hprv
  have hA : 0 < (2 - ell) ^ (1 / (p - 1)) := Real.rpow_pos_of_pos (by linarith) _
  apply (div_le_iff₀ hA).mpr
  apply max_le
  · exact (div_le_iff₀ hA).mp (pair_floor_of_weight hp hell1 (hx _) (hb i) hnxt)
  · exact (div_le_iff₀ hA).mp (pair_floor_of_weight hp hell1 (hx _) (hb i) hprv)

end HlawkaSchatten.AboveExponent.Geometry
