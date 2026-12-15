module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicGrowthParameters
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuAnchorsV2
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The original .338 diagonal scalar reserve on all p >= 17/4. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks Set

theorem log_diagonal_ratio_upper : Real.log (1361 / 269 : ℝ) ≤ (163 / 100 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 163 / 100) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1361 / 269)).mpr (by linarith only [h])

theorem log_curvature_eta_upper : Real.log (147 / 200 : ℝ) ≤ -(3 / 10 : ℝ) := by
  have he : Real.log (147 / 200 : ℝ) =
      Real.log (3 / 2 : ℝ) - Real.log 2 + Real.log (49 / 50 : ℝ) := by
    rw [← Real.log_div (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      ← Real.log_mul (by norm_num : (3 / 2 : ℝ) / 2 ≠ 0) (by norm_num : (49 / 50 : ℝ) ≠ 0)]
    norm_num
  rw [he]
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 50)
  linarith only [ht, log_three_halves_upper, log_two_gt_069]

noncomputable def diagonalLogBudget (p : ℝ) : ℝ :=
  Real.log ((p - 1) / p) + Real.log (269 / 1000 : ℝ) +
    (1 / (p - 1)) * Real.log (1361 / 269 : ℝ) + (17 / 100 : ℝ) * (p - 17 / 4)

theorem diagonalLogBudget_hasDerivAt_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ r : ℝ, HasDerivAt diagonalLogBudget r p ∧ 0 < r := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < p - 1 := by linarith
  have hl := (((hasDerivAt_id p).sub_const 1).div (hasDerivAt_id p) hp0.ne').log
    (by positivity : (p - 1) / p ≠ 0)
  have hi := (hasDerivAt_const p (1 : ℝ)).div ((hasDerivAt_id p).sub_const 1) hs0.ne'
  have hr := ((hasDerivAt_id p).sub_const (17 / 4 : ℝ)).const_mul (17 / 100 : ℝ)
  have hd : HasDerivAt diagonalLogBudget
      (1 / (p * (p - 1)) - Real.log (1361 / 269 : ℝ) / (p - 1) ^ 2 + 17 / 100) p := by
    convert! ((hl.add_const (Real.log (269 / 1000 : ℝ))).add
      (hi.mul_const (Real.log (1361 / 269 : ℝ)))).add hr using 1 <;>
      (try simp only [diagonalLogBudget, Pi.add_apply, Pi.mul_apply, Pi.div_apply,
        Pi.sub_apply, Function.comp_def, id_eq]) <;>
      field_simp [hp0.ne', hs0.ne'] <;> ring
  refine ⟨_, hd, ?_⟩
  have hrat : Real.log (1361 / 269 : ℝ) / (p - 1) ^ 2 < (17 / 100 : ℝ) := by
    apply (div_lt_iff₀ (sq_pos_of_pos hs0)).mpr
    nlinarith only [log_diagonal_ratio_upper, hp, sq_nonneg (p - 17 / 4)]
  have hpos : 0 < 1 / (p * (p - 1)) := by positivity
  linarith only [hrat, hpos]

theorem diagonalLogBudget_monotone : MonotoneOn diagonalLogBudget (Ici (17 / 4 : ℝ)) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ici (17 / 4 : ℝ)) ?_ ?_).monotoneOn
  · intro p hp
    obtain ⟨r, hd, _⟩ := diagonalLogBudget_hasDerivAt_pos hp
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hd, hr⟩ := diagonalLogBudget_hasDerivAt_pos (interior_subset hp)
    rwa [hd.deriv]

theorem diagonalLogBudget_exp {p : ℝ} (hp : 1 < p) :
    Real.exp (diagonalLogBudget p) = ((p - 1) / p) * (269 / 1000 : ℝ) *
      (1361 / 269 : ℝ) ^ (1 / (p - 1)) * Real.exp ((17 / 100 : ℝ) * (p - 17 / 4)) := by
  have hs0 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  unfold diagonalLogBudget
  rw [Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (by positivity : (0 : ℝ) < (p - 1) / p),
    Real.exp_log (by norm_num : (0 : ℝ) < 269 / 1000)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1361 / 269)]
  congr 2
  ring

theorem diagonalLogBudget_initial :
    (169 / 500 : ℝ) < Real.exp (diagonalLogBudget (17 / 4 : ℝ)) := by
  have hr := (RationalPower.le_natRat_rpow_iff
    (a := 1361) (b := 269) (c := 329) (d := 200) (m := 4) (n := 13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [diagonalLogBudget_exp (by norm_num : (1 : ℝ) < 17 / 4)]
  norm_num
  nlinarith only [hr]

theorem diagonal_curvature_scalar_budget {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (169 / 500 : ℝ) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
      ((p - 1) / p) * (1361 / 269 : ℝ) ^ (1 / (p - 1)) * (269 / 1000 : ℝ) *
        Real.exp (-(13 / 100 : ℝ) * (p - 17 / 4)) := by
  have hm := diagonalLogBudget_initial.trans_le (Real.exp_le_exp.mpr
    (diagonalLogBudget_monotone (le_refl (17 / 4 : ℝ)) hp hp))
  rw [diagonalLogBudget_exp (by linarith : 1 < p)] at hm
  have hscale := mul_lt_mul_of_pos_right hm
    (Real.exp_pos (-(3 / 10 : ℝ) * (p - 17 / 4)))
  have he : Real.exp ((17 / 100 : ℝ) * (p - 17 / 4)) *
      Real.exp (-(3 / 10 : ℝ) * (p - 17 / 4)) =
      Real.exp (-(13 / 100 : ℝ) * (p - 17 / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc _ (Real.exp _) _, he] at hscale
  have heta : (147 / 200 : ℝ) ^ (p - 17 / 4) ≤
      Real.exp (-(3 / 10 : ℝ) * (p - 17 / 4)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 147 / 200)]
    exact Real.exp_le_exp.mpr (by nlinarith only [log_curvature_eta_upper, hp])
  have hl := mul_le_mul_of_nonneg_left heta (by norm_num : (0 : ℝ) ≤ 169 / 500)
  nlinarith only [hl, hscale]

end HlawkaSchatten.AboveExponent.UpperRay
