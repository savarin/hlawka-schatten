module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLogGapRateV5
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicZRateV7
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicTrialIdentityV7
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLogRateBudgetV3

/-! The actual fixed-parameter logarithmic rate; no moving-minimizer derivative is used. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

private theorem quotient_rate_algebra {p D dD z dz E : ℝ}
    (hp : p ≠ 0) (hz : 1 - z ≠ 0) (hE : E ≠ 0) (hE1 : E - 1 ≠ 0) :
    ((2 * (1 - 1 / E) + 2 * p * (1 / E) * ((dD * p - D) / p ^ 2)) * (1 - z) +
        (2 * p * (1 - 1 / E)) * dz) / (1 - z) ^ 2 =
      (2 * p * (1 - 1 / E) / (1 - z)) *
        (dD / (p * (E - 1)) + (1 - (D / p) / (E - 1)) / p + dz / (1 - z)) := by
  field_simp [hp, hz, hE, hE1] <;> ring

noncomputable def scaledCyclicTrial (p t : ℝ) : ℝ :=
  2 * p * (1 - Real.exp (-(cyclicLogGap p t / p))) / (1 - cyclicZ p t)

theorem scaledCyclicTrial_eq_actual {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    scaledCyclicTrial p t = p / cyclicRatio p t := by
  have h := cyclic_trial_reciprocal_identity hp ht0 ht1
  simp only [neg_div] at h
  unfold scaledCyclicTrial
  calc
    _ = p * (2 * (1 - Real.exp (-(cyclicLogGap p t / p))) / (1 - cyclicZ p t)) := by ring
    _ = p * (1 / cyclicRatio p t) := by rw [h]
    _ = _ := by ring

theorem cyclicTrial_ratio_pos {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < cyclicRatio p t := by
  have hp0 : 0 < p := by linarith
  have hD : 0 < cyclicLogGap p t := lt_trans (by norm_num : (0 : ℝ) < 17 / 25)
    (cyclicLogGap_lower hp ht0 ht1)
  have hZ := cyclicZ_upper hp ht0 ht1
  have hn : 0 < 1 - Real.exp (-(cyclicLogGap p t / p)) := by
    have he := Real.exp_lt_exp.mpr
      (show -cyclicLogGap p t / p < 0 by exact div_neg_of_neg_of_pos (neg_neg_of_pos hD) hp0)
    simpa only [Real.exp_zero, sub_pos, neg_div] using he
  have hrec : 0 < 1 / cyclicRatio p t := by
    rw [cyclic_trial_reciprocal_identity hp ht0 ht1]
    simp only [neg_div]
    exact div_pos (mul_pos (by norm_num) hn) (by linarith only [hZ])
  exact one_div_pos.mp hrec

theorem scaledCyclicTrial_hasDerivAt_rate {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    ∃ df : ℝ, HasDerivAt (fun q : ℝ => scaledCyclicTrial q t) df p ∧
      -(67 / 1000 : ℝ) * scaledCyclicTrial p t ≤ df := by
  have hp0 : 0 < p := by linarith
  have htpos : 0 < t := by linarith
  let D := cyclicLogGap p t
  let dD := deriv (fun q : ℝ => cyclicLogGap q t) p
  let z := cyclicZ p t
  obtain ⟨dz, hz, hdz⟩ := cyclicZ_hasDerivAt_rate hp ht0 ht1
  have hD : HasDerivAt (fun q : ℝ => cyclicLogGap q t) dD p :=
    (cyclicLogGap_hasDerivAt hp0 htpos.le ht1).differentiableAt.hasDerivAt
  have hDpos : 0 < D := lt_trans (by norm_num : (0 : ℝ) < 17 / 25)
    (cyclicLogGap_lower hp ht0 ht1)
  have hzden : 0 < 1 - z := by
    have hh := cyclicZ_upper hp ht0 ht1
    change z < (551 / 1000 : ℝ) at hh
    linarith only [hh]
  let x := D / p
  let dx := (dD * p - D) / p ^ 2
  let N := 2 * p * (1 - Real.exp (-x))
  let dN := 2 * (1 - Real.exp (-x)) + 2 * p * Real.exp (-x) * dx
  let df := (dN * (1 - z) + N * dz) / (1 - z) ^ 2
  have hx : HasDerivAt (fun q : ℝ => cyclicLogGap q t / q) dx p := by
    convert! hD.div (hasDerivAt_id p) hp0.ne' using 1 <;> simp only [dx, D, id_eq, mul_one]
  have hN : HasDerivAt
      (fun q : ℝ => 2 * q * (1 - Real.exp (-(cyclicLogGap q t / q)))) dN p := by
    have hh := ((hasDerivAt_id p).const_mul 2).mul
      ((hasDerivAt_const p (1 : ℝ)).sub hx.neg.exp)
    convert! hh using 1 <;> (try simp only [dN, x, dx, D, Pi.sub_apply, Pi.neg_apply, id_eq]) <;> ring
  have hf : HasDerivAt (fun q : ℝ => scaledCyclicTrial q t) df p := by
    have hh := hN.div ((hasDerivAt_const p (1 : ℝ)).sub hz) hzden.ne'
    convert! hh using 1 <;> (try simp only [scaledCyclicTrial, df, N, z, x, D, Pi.sub_apply, Pi.div_apply, id_eq, zero_sub, mul_one, neg_div]) <;> ring
  have hx0 : 0 < x := div_pos hDpos hp0
  have hE := exponential_factor_bounds hx0
  have hExp : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
  have hNum : 0 < 1 - Real.exp (-x) := by
    have hh := Real.exp_lt_exp.mpr (neg_neg_of_pos hx0)
    simpa only [Real.exp_zero, sub_pos] using hh
  have hfpos : 0 < scaledCyclicTrial p t := by
    unfold scaledCyclicTrial
    exact div_pos (mul_pos (mul_pos (by norm_num) hp0) hNum) hzden
  let R := dD / (p * (Real.exp x - 1)) +
    (1 - x / (Real.exp x - 1)) / p + dz / (1 - z)
  have hR : -(67 / 1000 : ℝ) ≤ R := by
    exact cyclic_trial_logarithmic_rate_budget hp (cyclicLogGap_lower hp ht0 ht1).le
      (cyclicLogGap_rate_lower hp ht0 ht1) (cyclicZ_upper hp ht0 ht1).le hdz
  have he : df = scaledCyclicTrial p t * R := by
    unfold scaledCyclicTrial
    change df = (2 * p * (1 - Real.exp (-x)) / (1 - z)) * R
    dsimp only [df, dN, N, dx, R]
    simp only [hExp]
    exact quotient_rate_algebra hp0.ne' hzden.ne' (Real.exp_ne_zero x) hE.1.ne'
  refine ⟨df, hf, ?_⟩
  rw [he]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hR hfpos.le

end HlawkaSchatten.AboveExponent.UpperRay
