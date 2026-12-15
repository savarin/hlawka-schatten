module

public import HlawkaSchatten.AboveExponent.UpperRay.PairNormGapV3

/-! Original Q7 correction term, with all norm and mean inputs paid in the actual wrapper. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Calculus

theorem pair_correction_arithmetic {s x Q alpha R z0 z1 A : ℝ}
    (hs : 1 ≤ s) (hx : 0 < x) (hQ : 0 < Q) (halpha : 0 ≤ alpha) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hAid : A = (1 - x) * Q - alpha * x ^ s * (z0 + z1))
    (hsmall : x ≤ 1 → x ^ s ≤ Q ∧ Q - x ^ s ≤ s * (1 - x) / 2)
    (hlarge : 1 ≤ x → Q ≤ x ^ s)
    (hgap : (1 - x) * Q ≤ R ^ s * (|z0| + |z1|)) :
    alpha * (x ^ s / Q - 1) * (z0 + z1) ≤
      s * alpha * R ^ s * (z0 ^ 2 + z1 ^ 2) / Q ^ 2 := by
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hRp : 0 ≤ R ^ s := Real.rpow_nonneg hR s
  apply (le_div_iff₀ (sq_pos_of_pos hQ)).mpr
  have he : (alpha * (x ^ s / Q - 1) * (z0 + z1)) * Q ^ 2 =
      alpha * (x ^ s - Q) * (z0 + z1) * Q := by field_simp [hQ.ne'] <;> ring
  rw [he]
  by_cases hx1 : 1 ≤ x
  · have hnonpos : (1 - x) * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1) hQ.le
    have hprod : alpha * x ^ s * (z0 + z1) ≤ 0 := by nlinarith only [hAid, hA, hnonpos]
    have hAT : alpha * (z0 + z1) ≤ 0 := by
      have hp : 0 < x ^ s := Real.rpow_pos_of_pos hx s
      nlinarith only [hprod, hp]
    have hm := mul_nonpos_of_nonpos_of_nonneg hAT
      (mul_nonneg (sub_nonneg.mpr (hlarge hx1)) hQ.le)
    have hright : 0 ≤ s * alpha * R ^ s * (z0 ^ 2 + z1 ^ 2) := by positivity
    nlinarith only [hm, hright]
  · have hx1' : x ≤ 1 := (lt_of_not_ge hx1).le
    obtain ⟨hlo, hup⟩ := hsmall hx1'
    let M : ℝ := |z0| + |z1|
    have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hT : 0 ≤ (z0 + z1) + M := by
      dsimp only [M]
      linarith only [neg_abs_le z0, neg_abs_le z1]
    have hstep1 := mul_nonneg
      (mul_nonneg (mul_nonneg halpha (sub_nonneg.mpr hlo)) hQ.le) hT
    have hstep2 := mul_le_mul_of_nonneg_right
      (show 2 * (Q - x ^ s) ≤ s * (1 - x) by linarith only [hup])
      (mul_nonneg (mul_nonneg halpha hM) hQ.le)
    change (1 - x) * Q ≤ R ^ s * M at hgap
    have hstep3 := mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (mul_nonneg hs0 halpha) hM)
    have hM2 : M ^ 2 ≤ 2 * (z0 ^ 2 + z1 ^ 2) := by
      dsimp only [M]
      nlinarith only [sq_abs z0, sq_abs z1, sq_nonneg (|z0| - |z1|)]
    have hstep4 := mul_le_mul_of_nonneg_left hM2 (mul_nonneg (mul_nonneg hs0 halpha) hRp)
    nlinarith only [hstep1, hstep2, hstep3, hstep4]

theorem pair_relative_correction_upper {p b C r v0 v1 R : ℝ} (hp : 2 < p) (hb : 0 < b) (hC : 0 < C)
    (hr : 0 ≤ r) (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) (hv0 : |v0| ≤ R) (hv1 : |v1| ≤ R) :
    let x := b / C
    let Q := pairChordAverage p x
    let z0 := v0 - r * b
    let z1 := v1 - r * b
    (r * C) ^ (p - 1) * (x ^ (p - 1) / Q - 1) * (z0 + z1) ≤
      (p - 1) * (r * C) ^ (p - 1) * R ^ (p - 1) * (z0 ^ 2 + z1 ^ 2) / Q ^ 2 := by
  let x : ℝ := b / C
  let Q : ℝ := pairChordAverage p x
  let z0 : ℝ := v0 - r * b
  let z1 : ℝ := v1 - r * b
  let A : ℝ := powerRemainder p v0 (r * b) * z0 ^ 2 + powerRemainder p v1 (r * b) * z1 ^ 2
  have hx : 0 < x := div_pos hb hC
  have hQ : 0 < Q := (Real.rpow_pos_of_pos hx ((p - 1) / 2)).trans_le
    (pairChordAverage_ge_power (by linarith : 2 ≤ p) hx)
  have hA : 0 ≤ A := add_nonneg
    (mul_nonneg (powerRemainder_nonneg (by linarith : 1 ≤ p) _ _) (sq_nonneg _))
    (mul_nonneg (powerRemainder_nonneg (by linarith : 1 ≤ p) _ _) (sq_nonneg _))
  have hAid : A = (1 - x) * Q - (r * C) ^ (p - 1) * x ^ (p - 1) * (z0 + z1) :=
    pair_relative_remainder_sum hp hb hC hr hunit hactual
  have hgap := (le_div_iff₀ hQ).mp (pair_relative_secant_gap hp hb hC hr hunit hactual hv0 hv1)
  apply pair_correction_arithmetic (by linarith : 1 ≤ p - 1) hx hQ
    (Real.rpow_nonneg (mul_nonneg hr hC.le) _) ((abs_nonneg v0).trans hv0) hA hAid ?_ ?_ hgap
  · intro hx1
    have hl := (pairChordAverage_excess_upper (by linarith : 2 ≤ p) hx hx1).1
    have hu := (pairChordAverage_excess_upper (by linarith : 2 ≤ p) hx hx1).2
    change 0 ≤ Q - x ^ (p - 1) at hl
    exact ⟨by linarith only [hl], hu⟩
  · intro hx1
    have ht := pairChordAverage_trapezoid (by linarith : 2 ≤ p) hx
    change Q ≤ (1 + x ^ (p - 1)) / 2 at ht
    have hxpow := Real.one_le_rpow hx1 (by linarith : 0 ≤ p - 1)
    change Q ≤ x ^ (p - 1)
    nlinarith only [ht, hxpow]

end HlawkaSchatten.AboveExponent.UpperRay
