/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.AlignedLabels
public import HlawkaSchatten.AboveExponent.Reduction.NormalizedEnvelope
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# A common positive pair when two columns are positive

The remaining D column supplies the pair by strict dominance. If every
column is positive, the weighted envelope supplies a suitable pair.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem next_ne (i : Fin 3) : projectionNext i ≠ i := by
  fin_cases i <;> decide

private theorem prev_ne (i : Fin 3) : projectionPrev i ≠ i := by
  fin_cases i <;> decide

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem input_sum {p : ℝ} (Y : SharpTriple p) :
    ∑ i : Fin 3, lpNorm p (Y.inputs i) =
      inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
  simp only [Fin.sum_univ_three, inputSizeSum]

private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  rw [ht, sum_cyclic (fun r => Y.inputs r m) i]
  change Y.inputs i m + Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m -
    Y.inputs i m = Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m
  ring

private theorem pair_sum {p : ℝ} (Y : SharpTriple p) :
    ∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i) =
      pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
  simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev,
    pairSizeSum, add_comm, add_left_comm, add_assoc]


private theorem root_power {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (t ^ (1 / s)) ^ s = t := by
  rw [← Real.rpow_mul ht, one_div_mul_cancel hs.ne', Real.rpow_one]

private theorem envelope_charge_lt_one {p v R A : ℝ} (hp : 2 < p)
    (hv0 : 0 < v) (hv1 : v < 1) (hA : 0 < A)
    (hrel : A * (1 - v) = 2 * (R - v))
    (hRM : R ≤ scalarEnvelopeRoot p v) : A * R ^ (p - 1) < 1 := by
  let M := scalarEnvelopeRoot p v
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < p - 1 := by linarith
  have hR0 : 0 < R := by nlinarith only [hrel, mul_pos hA (sub_pos.mpr hv1), hv0]
  have hM0 : 0 < M := hR0.trans_le hRM
  have hvp : v ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hv0.le hv1 hp0
  have hbase : 0 ≤ (1 + v ^ p) / 2 := by positivity
  have hMp : M ^ p = (1 + v ^ p) / 2 := by
    dsimp only [M, scalarEnvelopeRoot]
    exact root_power hp0 hbase
  have hfrac0 : 0 < (p - 1) / p := div_pos hs0 hp0
  have hfrac1 : (p - 1) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  have hstrict := (Real.strictConcaveOn_rpow hfrac0 hfrac1).2
    (show (0 : ℝ) ≤ 1 by norm_num) (Real.rpow_nonneg hv0.le p) (ne_of_gt hvp)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hfracprod : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  have hMfrac : ((1 + v ^ p) / 2) ^ ((p - 1) / p) = M ^ (p - 1) := by
    rw [← hMp, ← Real.rpow_mul hM0.le, hfracprod]
  simp only [smul_eq_mul, Real.one_rpow, ← Real.rpow_mul hv0.le, hfracprod] at hstrict
  have hmean : 1 + v ^ (p - 1) < 2 * M ^ (p - 1) := by
    have he : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * v ^ p = (1 + v ^ p) / 2 := by ring
    rw [he, hMfrac] at hstrict
    linarith
  have hMv : 0 < M - v := by
    have hRv : v < R := by nlinarith only [hrel, mul_pos hA (sub_pos.mpr hv1)]
    linarith
  have hpow : R ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow hR0.le hRM hs0.le
  have hstep : 2 * (R - v) * R ^ (p - 1) ≤
      2 * (M - v) * M ^ (p - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hRM (Real.rpow_nonneg hR0.le (p - 1))
    have h2 := mul_le_mul_of_nonneg_left hpow hMv.le
    nlinarith only [h1, h2, hpow]
  have hMm : M * M ^ (p - 1) = M ^ p := by
    calc
      _ = M ^ (p - 1) * M := mul_comm _ _
      _ = M ^ ((p - 1) + 1) := by rw [Real.rpow_add hM0, Real.rpow_one]
      _ = M ^ p := by congr 1; ring
  have hvm : v * v ^ (p - 1) = v ^ p := by
    calc
      _ = v ^ (p - 1) * v := mul_comm _ _
      _ = v ^ ((p - 1) + 1) := by rw [Real.rpow_add hv0, Real.rpow_one]
      _ = v ^ p := by congr 1; ring
  have hnum : 2 * (M - v) * M ^ (p - 1) < 1 - v := by
    have hm := mul_lt_mul_of_pos_left hmean hv0
    nlinarith only [hm, hMp, hMm, hvm]
  have hbound : (A * R ^ (p - 1)) * (1 - v) < 1 - v := by
    calc
      _ = (A * (1 - v)) * R ^ (p - 1) := by ring
      _ = 2 * (R - v) * R ^ (p - 1) := by rw [hrel]
      _ ≤ 2 * (M - v) * M ^ (p - 1) := hstep
      _ < _ := hnum
  exact (mul_lt_mul_iff_left₀ (sub_pos.mpr hv1)).mp (by nlinarith only [hbound])

private theorem actual_pair_mean_envelope {p : ℝ} (hp : 2 < p) (Y : SharpTriple p) :
    (∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)) /
        (2 * (∑ i : Fin 3, lpNorm p (Y.inputs i))) ≤
      scalarEnvelopeRoot p (1 / (∑ i : Fin 3, lpNorm p (Y.inputs i))) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let S := inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let c := 1 / S
  have hS : 1 < S := Y.input_sum_gt_one
  have hS0 : 0 < S := zero_lt_one.trans hS
  have hc : 0 < c := one_div_pos.mpr hS0
  have hnorm (v : Fin 3 → ℝ) : lpNorm p (c • v) = c * lpNorm p v := by
    rw [lpNorm_smul hp0, abs_of_pos hc]
  have hne (i : Fin 3) : Y.inputs i ≠ 0 := by
    intro he
    have h := Y.input_pos i
    rw [he, lpNorm_zero hp0] at h
    linarith
  have hscaled : inputSizeSum (lpNorm p) (c • Y.inputs 0) (c • Y.inputs 1)
      (c • Y.inputs 2) = 1 := by
    calc
      _ = c * S := by dsimp only [inputSizeSum, S]; rw [hnorm, hnorm, hnorm]; ring
      _ = 1 := one_div_mul_cancel hS0.ne'
  have htotal : Y.inputs 0 + Y.inputs 1 + Y.inputs 2 = stationarityTotal Y.inputs := by
    ext m
    simp only [stationarityTotal, Finset.sum_apply, Fin.sum_univ_three, Pi.add_apply]
  have hscaledtotal : lpNorm p (c • Y.inputs 0 + c • Y.inputs 1 + c • Y.inputs 2) = c := by
    rw [← smul_add, ← smul_add, hnorm, htotal, Y.total_one, mul_one]
  have hscaledpair : pairSizeSum (lpNorm p) (c • Y.inputs 0) (c • Y.inputs 1)
      (c • Y.inputs 2) = c * (∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)) := by
    rw [pair_sum]
    simp only [pairSizeSum, ← smul_add, hnorm]
    ring
  have h := pairSizeSum_le_normalizedEnvelope hp1
    (c • Y.inputs 0) (c • Y.inputs 1) (c • Y.inputs 2)
    (smul_ne_zero hc.ne' (hne 0)) (smul_ne_zero hc.ne' (hne 1))
    (smul_ne_zero hc.ne' (hne 2)) hscaled
  rw [hscaledpair, hscaledtotal] at h
  rw [input_sum]
  change (∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)) / (2 * S) ≤ _
  have he : (∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)) / (2 * S) =
      c * (∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)) / 2 := by
    dsimp only [c]
    field_simp
  rw [he]
  linarith only [h]

private theorem exists_length_pair {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p) :
    ∃ k : Fin 3,
      (2 - sharpReciprocal p) ^ (1 / (p - 1)) * lpNorm p (stationarityPair Y.inputs k) ≤
        lpNorm p (Y.inputs (projectionNext k)) + lpNorm p (Y.inputs (projectionPrev k)) := by
  classical
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hs0 : 0 < p - 1 := by linarith
  let S := ∑ i : Fin 3, lpNorm p (Y.inputs i)
  let P := ∑ i : Fin 3, lpNorm p (stationarityPair Y.inputs i)
  let v := 1 / S
  let R := P / (2 * S)
  let A := 2 - sharpReciprocal p
  let B := A ^ (1 / (p - 1))
  have hS : 1 < S := by dsimp only [S]; rw [input_sum]; exact Y.input_sum_gt_one
  have hS0 : 0 < S := zero_lt_one.trans hS
  have hP0 : 0 < P := Finset.sum_pos (fun i _ => Y.pair_pos i) Finset.univ_nonempty
  have hR0 : 0 < R := div_pos hP0 (mul_pos (by norm_num) hS0)
  have hv0 : 0 < v := one_div_pos.mpr hS0
  have hv1 : v < 1 := (div_lt_one hS0).mpr hS
  have hA : 0 < A := by dsimp only [A]; linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  have hB : 0 < B := Real.rpow_pos_of_pos hA _
  have hcost : P = A * S + sharpReciprocal p := by
    dsimp only [P, A, S]
    rw [pair_sum, input_sum]
    have h := Y.cost_eq
    rw [Y.total_one, mul_one] at h
    exact h
  have hrel : A * (1 - v) = 2 * (R - v) := by
    dsimp only [v, R]
    rw [hcost]
    dsimp only [A]
    field_simp
    ring
  have hRM : R ≤ scalarEnvelopeRoot p v := actual_pair_mean_envelope hp2 Y
  have hcharge := envelope_charge_lt_one hp2 hv0 hv1 hA hrel hRM
  have hBR : B * R < 1 := by
    apply (Real.rpow_lt_rpow_iff (mul_nonneg hB.le hR0.le) zero_le_one hs0).mp
    rw [Real.mul_rpow hB.le hR0.le, root_power hs0 hA.le, Real.one_rpow]
    exact hcharge
  have hBP : B * P < 2 * S := by
    have h := (div_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) hS0)).mp
      (show B * P / (2 * S) < 1 by simpa only [mul_div_assoc] using hBR)
    exact h
  by_contra hn
  push Not at hn
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hn k)
  have hleft : (∑ k : Fin 3, (lpNorm p (Y.inputs (projectionNext k)) +
      lpNorm p (Y.inputs (projectionPrev k)))) = 2 * S := by
    dsimp only [S]
    simp [Fin.sum_univ_three, projectionNext, projectionPrev]
    ring
  have hright : (∑ k : Fin 3, B * lpNorm p (stationarityPair Y.inputs k)) = B * P := by
    rw [← Finset.mul_sum]
  change (∑ k : Fin 3, (lpNorm p (Y.inputs (projectionNext k)) +
      lpNorm p (Y.inputs (projectionPrev k)))) <
    ∑ k : Fin 3, B * lpNorm p (stationarityPair Y.inputs k) at hsum
  rw [hleft, hright] at hsum
  exact (not_lt_of_ge hBP.le) hsum

private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']

private theorem d_pair_length {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3) (hw : 0 < stationarityTotal Y.inputs k)
    (hD : Y.IsDColumn k k) :
    (2 - sharpReciprocal p) ^ (1 / (p - 1)) * lpNorm p (stationarityPair Y.inputs k) <
      lpNorm p (Y.inputs (projectionNext k)) + lpNorm p (Y.inputs (projectionPrev k)) := by
  have hs : 0 < p - 1 := by linarith [two_lt_criticalExponent.trans hp]
  let A := 2 - sharpReciprocal p
  let B := A ^ (1 / (p - 1))
  have hA : 0 < A := by dsimp only [A]; linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  have hB : 0 < B := Real.rpow_pos_of_pos hA _
  have hdom := Y.d_column_dominance hp k k hw hD
  have hsmall (i : Fin 3) (hi : i ≠ k) : B * Y.inputUnit i k < Y.pairUnit k k := by
    have hu : 0 < Y.inputUnit i k := div_pos (hD.2 i hi) (Y.input_pos i)
    apply (Real.rpow_lt_rpow_iff (mul_nonneg hB.le hu.le) hdom.1.le hs).mp
    rw [Real.mul_rpow hB.le hu.le, root_power hs hA.le]
    have h := hdom.2.2.1 i
    rw [abs_of_pos hu] at h
    exact h
  have hn := mul_lt_mul_of_pos_left (hsmall _ (next_ne k)) (Y.input_pos (projectionNext k))
  have hp' := mul_lt_mul_of_pos_left (hsmall _ (prev_ne k)) (Y.input_pos (projectionPrev k))
  have hid : lpNorm p (stationarityPair Y.inputs k) * Y.pairUnit k k =
      lpNorm p (Y.inputs (projectionNext k)) * Y.inputUnit (projectionNext k) k +
        lpNorm p (Y.inputs (projectionPrev k)) * Y.inputUnit (projectionPrev k) k := by
    rw [unit_product, unit_product]
    unfold SharpTriple.pairUnit
    rw [mul_div_cancel₀ _ (Y.pair_pos k).ne', pair_vectors]
    rfl
  have hprod : (B * lpNorm p (stationarityPair Y.inputs k)) * Y.pairUnit k k <
      (lpNorm p (Y.inputs (projectionNext k)) + lpNorm p (Y.inputs (projectionPrev k))) *
        Y.pairUnit k k := by
    calc
      _ = B * (lpNorm p (stationarityPair Y.inputs k) * Y.pairUnit k k) := by ring
      _ = lpNorm p (Y.inputs (projectionNext k)) * (B * Y.inputUnit (projectionNext k) k) +
          lpNorm p (Y.inputs (projectionPrev k)) * (B * Y.inputUnit (projectionPrev k) k) := by
        rw [hid]
        ring
      _ < lpNorm p (Y.inputs (projectionNext k)) * Y.pairUnit k k +
          lpNorm p (Y.inputs (projectionPrev k)) * Y.pairUnit k k := add_lt_add hn hp'
      _ = _ := by ring
  exact (mul_lt_mul_iff_left₀ hdom.1).mp hprod

private theorem remaining_eq {m n k c : Fin 3} (hmn : m ≠ n)
    (hkm : k ≠ m) (hkn : k ≠ n) (hcm : c ≠ m) (hcn : c ≠ n) : c = k := by
  fin_cases m <;> fin_cases n <;> fin_cases k <;> fin_cases c <;> simp_all

/-- Two T columns supply one everywhere-positive pair with the required length bound. -/
theorem SharpTriple.exists_common_positive_pair_of_two_t {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hlabel : ∀ m : Fin 3, Y.HasColumnLabel m m)
    (m n : Fin 3) (hmn : m ≠ n) (hm : Y.IsTColumn m m) (hn : Y.IsTColumn n n) :
    ∃ k : Fin 3,
      (∀ c : Fin 3, 0 < Y.inputs (projectionNext k) c ∧
        0 < Y.inputs (projectionPrev k) c) ∧
      (2 - sharpReciprocal p) ^ (1 / (p - 1)) * lpNorm p (stationarityPair Y.inputs k) ≤
        lpNorm p (Y.inputs (projectionNext k)) + lpNorm p (Y.inputs (projectionPrev k)) := by
  classical
  by_cases hD : ∃ k : Fin 3, Y.IsDColumn k k
  · obtain ⟨k, hk⟩ := hD
    have hkm : k ≠ m := by
      intro he
      subst k
      linarith [hk.1, hm.1 m]
    have hkn : k ≠ n := by
      intro he
      subst k
      linarith [hk.1, hn.1 n]
    refine ⟨k, ?_, (d_pair_length hp Y k (hw k) hk).le⟩
    intro c
    rcases hlabel c with hc | hc
    · have hcm : c ≠ m := by
        intro he
        subst c
        linarith [hc.1, hm.1 m]
      have hcn : c ≠ n := by
        intro he
        subst c
        linarith [hc.1, hn.1 n]
      have he := remaining_eq hmn hkm hkn hcm hcn
      subst c
      exact ⟨hk.2 _ (next_ne k), hk.2 _ (prev_ne k)⟩
    · exact ⟨hc.1 _, hc.1 _⟩
  · have ht (c : Fin 3) : Y.IsTColumn c c :=
      (hlabel c).resolve_left (fun hc => hD ⟨c, hc⟩)
    obtain ⟨k, hk⟩ := exists_length_pair hp Y
    exact ⟨k, (fun c => ⟨(ht c).1 _, (ht c).1 _⟩), hk⟩

end HlawkaSchatten.AboveExponent
