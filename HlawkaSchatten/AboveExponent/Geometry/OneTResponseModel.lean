/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.OneTInterlacing
public import HlawkaSchatten.AboveExponent.Calculus.OneTResponse

/-!
# The scalar response is the actual positive column

The two scalar response arguments, their domains and their angular
identity are all derived from the same actual sharp triple.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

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

private theorem gradient_pos (p x : ℝ) (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

private theorem response_balance {s T F H V : ℝ} (hs : 0 < s)
    (hT : 0 ≤ T) (hF : 0 ≤ F) (hV : 0 < V) (hVH : V < H)
    (he : T ^ s + V ^ s = H ^ s + F ^ s) :
    F / V < T / V ∧ positiveColumnResponse s (F / V) (T / V) = T / H := by
  have hH : 0 < H := hV.trans hVH
  have hpow := Real.rpow_lt_rpow hV.le hVH hs
  have hFTpow : F ^ s < T ^ s := by linarith only [he, hpow]
  have hFT : F < T := (Real.rpow_lt_rpow_iff hF hT hs).mp hFTpow
  refine ⟨(div_lt_div_iff_of_pos_right hV).mpr hFT, ?_⟩
  have hVpow : 0 < V ^ s := Real.rpow_pos_of_pos hV s
  have hbase : 1 + (T / V) ^ s - (F / V) ^ s = (H / V) ^ s := by
    rw [Real.div_rpow hT hV.le, Real.div_rpow hF hV.le, Real.div_rpow hH.le hV.le]
    field_simp [hVpow.ne']
    linarith only [he]
  unfold positiveColumnResponse
  rw [hbase, ← Real.rpow_mul (div_nonneg hH.le hV.le), mul_one_div_cancel hs.ne', Real.rpow_one]
  field_simp [hV.ne', hH.ne']

/-- Both original response functions and their domains are the same actual T-column data. -/
theorem SharpTriple.one_t_response_model {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → Y.IsDColumn m m) :
    let alpha := (2 - sharpReciprocal p) ^ (1 / (p - 1))
    let V := sharpReciprocal p ^ (1 / (p - 1)) * stationarityTotal Y.inputs k
    let x := Y.pairUnit (projectionNext k) k / V
    let g := Y.pairUnit (projectionPrev k) k / V
    let z := alpha * Y.inputUnit k k / V
    let t := alpha * Y.inputUnit (projectionPrev k) k / V
    let t' := alpha * Y.inputUnit (projectionNext k) k / V
    (0 < x ∧ x < 1 ∧ x < t ∧ positiveColumnResponse (p - 1) x t =
      alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k) ∧
    (0 < g ∧ g < 1 ∧ g < t' ∧ positiveColumnResponse (p - 1) g t' =
      alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k) ∧
    0 < z ∧ z < x ∧ z < g ∧ x ^ (p - 1) + g ^ (p - 1) = 1 + z ^ (p - 1) := by
  dsimp only
  let l := sharpReciprocal p
  let A := 2 - l
  let alpha := A ^ (1 / (p - 1))
  let eta := l ^ (1 / (p - 1))
  let V := eta * stationarityTotal Y.inputs k
  let x := Y.pairUnit (projectionNext k) k / V
  let g := Y.pairUnit (projectionPrev k) k / V
  let z := alpha * Y.inputUnit k k / V
  let t := alpha * Y.inputUnit (projectionPrev k) k / V
  let t' := alpha * Y.inputUnit (projectionNext k) k / V
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent.trans hp]
  have hl0 : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hl1 : l < 1 := (sharpReciprocal_pos_and_lt_one hp).2
  have hA : 0 < A := by dsimp only [A]; linarith only [hl1]
  have halpha : 0 < alpha := Real.rpow_pos_of_pos hA _
  have heta : 0 < eta := Real.rpow_pos_of_pos hl0 _
  have heta1 : eta < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hl0.le hl1 (one_div_pos.mpr hs)
  have hV : 0 < V := mul_pos heta (hw k)
  have hU (j : Fin 3) : 0 < Y.inputUnit j k := div_pos (hT.1 j) (Y.input_pos j)
  have hB (j : Fin 3) : 0 < Y.pairUnit j k := by
    unfold SharpTriple.pairUnit
    apply div_pos _ (Y.pair_pos j)
    rw [pair_entries]
    exact add_pos (hT.1 _) (hT.1 _)
  have hlabel (m : Fin 3) : Y.HasColumnLabel m m := by
    by_cases hm : m = k
    · subst m
      exact Or.inr hT
    · exact Or.inl (hD m hm)
  have hhead := (Y.column_labels_bijective_and_t_head hp hw (fun m => m) hlabel).2 k hT
  have hVH : V < Y.pairUnit k k := by
    have hh := mul_lt_mul_of_pos_right heta1 (hw k)
    dsimp only [V]
    nlinarith only [hh, hhead]
  have hrootA : alpha ^ (p - 1) = A := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hrootl : eta ^ (p - 1) = l := by
    dsimp only [eta]
    rw [← Real.rpow_mul hl0.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hVs : V ^ (p - 1) = l * stationarityTotal Y.inputs k ^ (p - 1) := by
    dsimp only [V]
    rw [Real.mul_rpow heta.le (hw k).le, hrootl]
  have hsta (j : Fin 3) : (alpha * Y.inputUnit j k) ^ (p - 1) + V ^ (p - 1) =
      Y.pairUnit (projectionNext j) k ^ (p - 1) + Y.pairUnit (projectionPrev j) k ^ (p - 1) := by
    rw [Real.mul_rpow halpha.le (hU j).le, hrootA, hVs]
    have hh := Y.stationarity hp j k
    change A * powerGradient p (Y.inputUnit j k) =
      powerGradient p (Y.pairUnit (projectionNext j) k) +
        powerGradient p (Y.pairUnit (projectionPrev j) k) -
        l * powerGradient p (stationarityTotal Y.inputs k) at hh
    rw [gradient_pos p _ (hU j), gradient_pos p _ (hB _), gradient_pos p _ (hB _),
      gradient_pos p _ (hw k)] at hh
    linarith only [hh]
  have hnext : projectionNext (projectionNext k) = projectionPrev k := by fin_cases k <;> decide
  have hprev : projectionPrev (projectionPrev k) = projectionNext k := by fin_cases k <;> decide
  have hnp : projectionNext (projectionPrev k) = k := by fin_cases k <;> decide
  have hpn : projectionPrev (projectionNext k) = k := by fin_cases k <;> decide
  have hn := hsta (projectionNext k)
  have ht := hsta (projectionPrev k)
  rw [hnext, hpn] at hn
  rw [hnp, hprev] at ht
  have hrespT := response_balance hs (mul_pos halpha (hU _)).le (hB (projectionNext k)).le hV hVH ht
  have hn' : (alpha * Y.inputUnit (projectionNext k) k) ^ (p - 1) + V ^ (p - 1) =
      Y.pairUnit k k ^ (p - 1) + Y.pairUnit (projectionPrev k) k ^ (p - 1) := by
    simpa only [add_comm] using hn
  have hrespT' := response_balance hs (mul_pos halpha (hU _)).le (hB (projectionPrev k)).le hV hVH hn'
  have hneN : projectionNext k ≠ k := by fin_cases k <;> decide
  have hneP : projectionPrev k ≠ k := by fin_cases k <;> decide
  have hinterN := Y.one_t_scaled_interlacing hp k hw hT hD (projectionNext k) hneN
  have hinterP := Y.one_t_scaled_interlacing hp k hw hT hD (projectionPrev k) hneP
  have hx : 0 < x := div_pos (hB _) hV
  have hg : 0 < g := div_pos (hB _) hV
  have hx1 : x < 1 := (div_lt_one hV).mpr hinterN.2
  have hg1 : g < 1 := (div_lt_one hV).mpr hinterP.2
  have hz : 0 < z := div_pos (mul_pos halpha (hU k)) hV
  have hzx : z < x := (div_lt_div_iff_of_pos_right hV).mpr hinterN.1
  have hzg : z < g := (div_lt_div_iff_of_pos_right hV).mpr hinterP.1
  have hangular : x ^ (p - 1) + g ^ (p - 1) = 1 + z ^ (p - 1) := by
    have hh := hsta k
    dsimp only [x, g, z]
    rw [Real.div_rpow (hB _).le hV.le, Real.div_rpow (hB _).le hV.le,
      Real.div_rpow (mul_pos halpha (hU k)).le hV.le]
    field_simp [(Real.rpow_pos_of_pos hV (p - 1)).ne']
    linarith only [hh]
  exact ⟨⟨hx, hx1, hrespT.1, hrespT.2⟩, ⟨hg, hg1, hrespT'.1, hrespT'.2⟩, hz, hzx, hzg, hangular⟩

end HlawkaSchatten.AboveExponent
