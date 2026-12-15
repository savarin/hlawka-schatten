module

public import HlawkaSchatten.AboveExponent.UpperRay.ExponentialDeficitChordV2
public import HlawkaSchatten.AboveExponent.UpperRay.ReciprocalEnvelopeAnchors

/-! The original Appendix Q3 reciprocal envelope.
The actual fixed-trial baseline comparison is a separate input, not the final ray theorem. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay

theorem reciprocal_envelope_normalized {h ell : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (htrial : ell ≤ (2121 / 500 : ℝ) *
      (1 - Real.exp (-(Real.log 2 / (17 / 4 : ℝ)) * h))) :
    ell ≤ (639 / 1000 : ℝ) * h * (1 + (9 / 100 : ℝ) * (1 - h)) := by
  let c : ℝ := Real.log 2 / (17 / 4 : ℝ)
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hchord := exp_deficit_chord hc hh0 hh1
  have hca : (2121 / 500 : ℝ) * c ≤ (639 / 1000 : ℝ) * (109 / 100 : ℝ) :=
    fixed_reciprocal_envelope_slope
  have he : Real.exp (-c) = (2 : ℝ) ^ (-(4 / 17 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [c]
    ring
  have hcb : (2121 / 500 : ℝ) * (1 - Real.exp (-c)) ≤ (639 / 1000 : ℝ) := by
    rw [he]
    exact fixed_reciprocal_envelope_value
  have hcombo := add_le_add
    (mul_le_mul_of_nonneg_left hca (sub_nonneg.mpr hh1))
    (mul_le_mul_of_nonneg_left hcb hh0.le)
  have hscaled := mul_le_mul_of_nonneg_left hcombo hh0.le
  have hchordscaled := mul_le_mul_of_nonneg_left hchord
    (by norm_num : (0 : ℝ) ≤ 2121 / 500)
  calc
    ell ≤ (2121 / 500 : ℝ) * (1 - Real.exp (-c * h)) := htrial
    _ ≤ h * ((1 - h) * ((2121 / 500 : ℝ) * c) +
        h * ((2121 / 500 : ℝ) * (1 - Real.exp (-c)))) := by
      nlinarith only [hchordscaled]
    _ ≤ h * ((1 - h) * ((639 / 1000 : ℝ) * (109 / 100 : ℝ)) +
        h * (639 / 1000 : ℝ)) := hscaled
    _ = _ := by ring

theorem reciprocal_envelope_linear {h ell : ℝ} (hh1 : h ≤ 1)
    (hell : ell ≤ (639 / 1000 : ℝ) * h * (1 + (9 / 100 : ℝ) * (1 - h))) :
    ell ≤ (639 / 1000 : ℝ) - (29 / 50 : ℝ) * (1 - h) := by
  nlinarith [sq_nonneg (h - 1)]

theorem reciprocal_envelope_from_baseline {p ell : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (htrial : ell ≤ (2121 / 1000 : ℝ) * (2 * (1 - (2 : ℝ) ^ (-(1 / p))))) :
    let h : ℝ := (17 / 4 : ℝ) / p
    ell ≤ (639 / 1000 : ℝ) * h * (1 + (9 / 100 : ℝ) * (1 - h)) ∧
      ell ≤ (639 / 1000 : ℝ) - (29 / 50 : ℝ) * (1 - h) := by
  let h : ℝ := (17 / 4 : ℝ) / p
  have hp0 : 0 < p := by linarith
  have hh0 : 0 < h := div_pos (by norm_num) hp0
  have hh1 : h ≤ 1 := (div_le_one hp0).mpr hp
  have he : (2 : ℝ) ^ (-(1 / p)) =
      Real.exp (-(Real.log 2 / (17 / 4 : ℝ)) * h) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [h]
    ring
  rw [he] at htrial
  have hraw : ell ≤ (2121 / 500 : ℝ) *
      (1 - Real.exp (-(Real.log 2 / (17 / 4 : ℝ)) * h)) := by
    nlinarith only [htrial]
  have he := reciprocal_envelope_normalized hh0 hh1 hraw
  exact ⟨he, reciprocal_envelope_linear hh1 he⟩

end HlawkaSchatten.AboveExponent.UpperRay
