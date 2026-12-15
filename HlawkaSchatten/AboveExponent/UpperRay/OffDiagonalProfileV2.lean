module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicGrowthParameters
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicReference
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Original Appendix Q7 off-diagonal scalar profile on the whole closed upper ray. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def offDiagonalLogProfile (p : ℝ) : ℝ :=
  Real.log (1361 / 1000 : ℝ) + Real.log ((p - 1) / 2) +
    (p - 2) / 3 * ((-2 / p) * Real.log 3 + (13 / (4 * (p - 1))) * Real.log (5 / 8 : ℝ))

theorem log_five_eighths_lower : -(3 / 5 : ℝ) ≤ Real.log (5 / 8 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 5)
  have he : Real.log (5 / 8 : ℝ) = -Real.log (8 / 5 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  rw [he]
  linarith only [h]

theorem offDiagonalLogProfile_hasDerivAt_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ r : ℝ, HasDerivAt offDiagonalLogProfile r p ∧ 0 < r := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < p - 1 := by linarith
  have hlin := ((hasDerivAt_id p).sub_const 1).div_const 2
  have hlog := hlin.log (by positivity : (p - 1) / 2 ≠ 0)
  have ha := (hasDerivAt_const p (-2 : ℝ)).div (hasDerivAt_id p) hp0.ne'
  have hb := (hasDerivAt_const p (13 : ℝ)).div
    (((hasDerivAt_id p).sub_const 1).const_mul 4) (by positivity : 4 * (p - 1) ≠ 0)
  have hprod := (((hasDerivAt_id p).sub_const 2).div_const 3).fun_mul
    ((ha.mul_const (Real.log 3)).add (hb.mul_const (Real.log (5 / 8 : ℝ))))
  have hd : HasDerivAt offDiagonalLogProfile
      (1 / (p - 1) - 4 * Real.log 3 / (3 * p ^ 2) +
        13 * Real.log (5 / 8 : ℝ) / (12 * (p - 1) ^ 2)) p := by
    convert! (hlog.const_add (Real.log (1361 / 1000 : ℝ))).add hprod using 1 <;>
      (try simp only [offDiagonalLogProfile, Pi.add_apply, Pi.mul_apply,
        Pi.div_apply, Pi.sub_apply, Function.comp_def, id_eq]) <;>
      field_simp [hp0.ne', hs0.ne'] <;> ring
  refine ⟨_, hd, ?_⟩
  have hsp : (p - 1) ^ 2 ≤ p ^ 2 := by nlinarith
  have hlog3 := log_three_upper_for_cyclic_growth
  have hlog3nonneg : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ 16 * Real.log (3 : ℝ))
  have hm2 := mul_le_mul_of_nonneg_right hlog3 (sq_nonneg p)
  have hm3 := mul_le_mul_of_nonneg_right log_five_eighths_lower (sq_nonneg p)
  have hn : 0 < 12 * (p - 1) * p ^ 2 - 16 * Real.log 3 * (p - 1) ^ 2 +
      13 * Real.log (5 / 8 : ℝ) * p ^ 2 := by
    have hpoly : 12 * (p - 1) * p ^ 2 ≥ 39 * p ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by linarith : (39 : ℝ) ≤ 12 * (p - 1)) (sq_nonneg p)
    nlinarith [sq_pos_of_pos hp0]
  have he : 1 / (p - 1) - 4 * Real.log 3 / (3 * p ^ 2) +
      13 * Real.log (5 / 8 : ℝ) / (12 * (p - 1) ^ 2) =
      (12 * (p - 1) * p ^ 2 - 16 * Real.log 3 * (p - 1) ^ 2 +
        13 * Real.log (5 / 8 : ℝ) * p ^ 2) / (12 * (p - 1) ^ 2 * p ^ 2) := by
    field_simp [hp0.ne', hs0.ne'] <;> ring
  rw [he]
  exact div_pos hn (by positivity)

theorem offDiagonalLogProfile_monotone : MonotoneOn offDiagonalLogProfile (Ici (17 / 4 : ℝ)) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ici (17 / 4 : ℝ)) ?_ ?_).monotoneOn
  · intro p hp
    obtain ⟨r, hd, _⟩ := offDiagonalLogProfile_hasDerivAt_pos hp
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hd, hr⟩ := offDiagonalLogProfile_hasDerivAt_pos (interior_subset hp)
    rwa [hd.deriv]

end HlawkaSchatten.AboveExponent.UpperRay
