module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicReference
public import HlawkaSchatten.AboveExponent.Calculus.PowerRemainder

/-! Exact actual/cyclic unit geometry for the original Q7 norm-support consumers. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

theorem curvature_normalized_power_sum {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (hx : 0 < lpNorm p x) : powerSum p (fun m => x m / lpNorm p x) = 1 := by
  have he : (fun m => x m / lpNorm p x) = (1 / lpNorm p x) • x := by
    ext m
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hn : lpNorm p (fun m => x m / lpNorm p x) = 1 := by
    rw [he, lpNorm_smul hp, abs_of_pos (one_div_pos.mpr hx)]
    field_simp [hx.ne']
  have h := lpNorm_rpow hp (fun m => x m / lpNorm p x)
  rw [hn, Real.one_rpow] at h
  simpa only [powerSum, Real.norm_eq_abs] using h.symm

theorem curvature_reference_input_unit {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) (i m : Fin 3) :
    cyclicReference p tau i m / lpNorm p (cyclicReference p tau i) =
      projectionStar (1 / cyclicA p tau) (tau / cyclicA p tau) i m := by
  have hn := cyclicReference_norms (by linarith only [hp]) ht
  have hA : 0 < cyclicA p tau := cyclicA_pos (by linarith only [ht.1])
  rw [hn.2.2.2.2.2.1 i]
  unfold cyclicReference cyclicReferenceInputLength projectionStar
  by_cases hm : m = i
  · subst m
    simp only [ite_true]
    field_simp [hA.ne', hn.1.ne'] <;> ring
  · simp only [if_neg hm, if_neg (Ne.symm hm)]
    field_simp [hA.ne', hn.1.ne'] <;> ring

theorem curvature_reference_pair_unit {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) (i m : Fin 3) :
    stationarityPair (cyclicReference p tau) i m /
        lpNorm p (stationarityPair (cyclicReference p tau) i) =
      if m = i then 2 / cyclicB p tau else ((1 - tau) / 2) * (2 / cyclicB p tau) := by
  have hn := cyclicReference_norms (by linarith only [hp]) ht
  have hB : 0 < cyclicB p tau := by
    have h := cyclicB_ge_two (by linarith only [hp] : 0 < p) tau
    linarith only [h]
  have hs : stationarityPair (cyclicReference p tau) i m =
      cyclicReferenceScale p tau * (if m = i then 2 else 1 - tau) := by
    fin_cases i <;> fin_cases m <;>
      simp [stationarityPair, stationarityTotal, cyclicReference, Fin.sum_univ_three] <;> ring
  rw [hn.2.2.2.2.2.2 i, hs]
  unfold cyclicReferencePairLength
  by_cases hm : m = i
  · rw [if_pos hm, if_pos hm]
    field_simp [hB.ne', hn.1.ne'] <;> ring
  · rw [if_neg hm, if_neg hm]
    field_simp [hB.ne', hn.1.ne'] <;> ring

theorem curvature_powerRemainder_neg_neg (p x y : ℝ) :
    powerRemainder p (-x) (-y) = powerRemainder p x y := by
  have he : (fun t : ℝ => (1 - t) * |(-y) + t * ((-x) - (-y))| ^ (p - 2)) =
      (fun t : ℝ => (1 - t) * |y + t * (x - y)| ^ (p - 2)) := by
    funext t
    rw [show (-y) + t * ((-x) - (-y)) = -(y + t * (x - y)) by ring, abs_neg]
  unfold powerRemainder
  rw [he]

theorem curvature_scale_bounds {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) ∧
      ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) ≤ 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hh0 : 0 < (17 / 4 : ℝ) / p := div_pos (by norm_num) hp0
  have hh1 : (17 / 4 : ℝ) / p ≤ 1 := (div_le_one hp0).mpr hp
  have hb0 : 0 < (147 / 200 : ℝ) ^ (p - 17 / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : (147 / 200 : ℝ) ^ (p - 17 / 4) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 147 / 200) (by norm_num : (147 / 200 : ℝ) ≤ 1)
      (show 0 ≤ p - 17 / 4 by linarith only [hp])
    simpa only [Real.rpow_zero] using h
  refine ⟨mul_pos hh0 hb0, ?_⟩
  have h := mul_le_mul_of_nonneg_right hh1 hb0.le
  nlinarith only [h, hb1]

end HlawkaSchatten.AboveExponent.UpperRay
