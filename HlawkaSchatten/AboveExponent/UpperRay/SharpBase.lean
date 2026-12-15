module

public import HlawkaSchatten.AboveExponent.Reduction.SharpData
public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialTransfer
public import HlawkaSchatten.AboveExponent.UpperRay.ReciprocalEnvelopeV2

/-! Actual attained sharp data and the original reciprocal envelope on the full upper ray. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem upper_ray_above_critical {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) : criticalExponent < p := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) < (3 / 2 : ℝ) ^ (3 : ℕ))
  rw [Real.log_pow] at h
  have hc : criticalExponent < 3 := (div_lt_iff₀ hlog).mpr (by simpa using h)
  linarith only [hc, hp]

theorem sharp_upper_ray_reciprocal {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < sharpReciprocal p ∧ sharpReciprocal p ≤ 1 / cyclicConstant p ∧
      1 / cyclicConstant p < (639 / 1000 : ℝ) ∧
      (1361 / 1000 : ℝ) < 2 - sharpReciprocal p := by
  have hl := sharpReciprocal_pos_and_lt_one (upper_ray_above_critical hp)
  have hc := sharpReciprocal_le_reciprocalCyclic (by linarith : 1 < p)
  have hf := (FixedTrial.inverse_cyclic_bounds hp).2
  exact ⟨hl.1, hc, hf, by linarith only [hc, hf]⟩

theorem sharp_upper_ray_nonempty {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    Nonempty (SharpTriple p) := sharpTriple_nonempty (upper_ray_above_critical hp)

theorem sharp_upper_ray_envelope {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    let h := (17 / 4 : ℝ) / p
    sharpReciprocal p ≤ (639 / 1000 : ℝ) * h * (1 + (9 / 100 : ℝ) * (1 - h)) ∧
      sharpReciprocal p ≤ (639 / 1000 : ℝ) - (29 / 50 : ℝ) * (1 - h) := by
  apply reciprocal_envelope_from_baseline hp
  exact (sharpReciprocal_le_reciprocalCyclic (by linarith : 1 < p)).trans
    (FixedTrial.inverse_cyclic_le_scaled_base hp)

theorem sharp_upper_ray_sum_le_three {p : ℝ} (Y : SharpTriple p) :
    inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) ≤ 3 := by
  unfold inputSizeSum
  linarith only [Y.input_le_one 0, Y.input_le_one 1, Y.input_le_one 2]

theorem sharp_upper_ray_pair_sum {p : ℝ} (Y : SharpTriple p) :
    (∑ i, lpNorm p (stationarityPair Y.inputs i)) =
      inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) + 1 +
      (1 - sharpReciprocal p) *
        (inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have hpairs : (∑ i, lpNorm p (stationarityPair Y.inputs i)) =
      pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    have h0 : stationarityPair Y.inputs 0 = Y.inputs 1 + Y.inputs 2 := by
      ext m
      simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three,
        Finset.sum_apply, Pi.add_apply, Pi.sub_apply]
      ring
    have h1 : stationarityPair Y.inputs 1 = Y.inputs 0 + Y.inputs 2 := by
      ext m
      simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three,
        Finset.sum_apply, Pi.add_apply, Pi.sub_apply]
      ring
    have h2 : stationarityPair Y.inputs 2 = Y.inputs 0 + Y.inputs 1 := by
      ext m
      simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three,
        Finset.sum_apply, Pi.add_apply, Pi.sub_apply]
      ring
    simp only [Fin.sum_univ_three, h0, h1, h2, pairSizeSum]
    ring
  rw [hpairs, Y.cost_eq, Y.total_one]
  ring

end HlawkaSchatten.AboveExponent.UpperRay
