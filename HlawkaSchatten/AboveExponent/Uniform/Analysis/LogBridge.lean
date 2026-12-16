/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Uniform logarithmic residual transport, with its exact scalar endpoint rule. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

/-- A residual bound for `H' - H L'` controls the logarithmic error from the midpoint. -/
theorem log_midpoint_error_of_residual
    {H L DH DL : ℝ → ℝ} {b R : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, b ≤ H x)
    (hdH : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (DH x) x)
    (hdL : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt L (DL x) x)
    (hres : ∀ x ∈ Icc (0 : ℝ) 1, |DH x - H x * DL x| ≤ R)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(Real.log (H x) - L x) - (Real.log (H (1/2)) - L (1/2))| ≤ R / (2*b) := by
  let f : ℝ → ℝ := fun y => Real.log (H y) - L y
  let df : ℝ → ℝ := fun y => DH y / H y - DL y
  have hd (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : HasDerivAt f (df y) y :=
    ((hdH y hy).log (hb.trans_le (hH y hy)).ne').sub (hdL y hy)
  have hdBound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : ‖df y‖ ≤ R/b := by
    have hp : 0 < H y := hb.trans_le (hH y hy)
    have he : df y = (DH y - H y * DL y) / H y := by
      dsimp only [df]
      field_simp [hp.ne']
    rw [he, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (hres y hy) hp.le).trans
      (div_le_div_of_nonneg_left hR hb (hH y hy))
  have hmid : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy).hasDerivWithinAt) hdBound (convex_Icc (0 : ℝ) 1) hmid hx
  simp only [Real.norm_eq_abs] at he
  have hdist : |x - (1/2 : ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have he' : |f x - f (1/2)| ≤ (R/b)*(1/2) := by
    exact he.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg hR hb.le))
  convert he' using 1 <;> (try dsimp only [f]) <;> field_simp [hb.ne'] <;> ring

/-- The exact 13-term point-log upper bound retains the essential factor `1/27`. -/
theorem log_atanh_thirteen_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let S := ∑ i ∈ Finset.range 13, x ^ (2*i+1) / (2*i+1 : ℝ)
    2*S ≤ Real.log ((1+x)/(1-x)) ∧
      Real.log ((1+x)/(1-x)) ≤ 2*S + 2*x^27/(27*(1-x^2)) := by
  let F : ℝ → ℝ := fun y => (1/2 : ℝ)*Real.log ((1+y)/(1-y)) -
    ∑ i ∈ Finset.range 13, y ^ (2*i+1) / (2*i+1 : ℝ)
  let G : ℝ → ℝ := fun y => y^27/(27*(1-x^2)) - F y
  have hden : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0 < 1+x)]
  have hd (y : ℝ) (hy : y ∈ Icc (0 : ℝ) x) :
      HasDerivAt G (y^26/(1-x^2) - (y^2)^13/(1-y^2)) y := by
    have hy1 : y < 1 := hy.2.trans_lt hx1
    have hf := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range
      13 (by linarith [hy.1] : -1 < y) hy1
    convert! ((hasDerivAt_pow 27 y).div_const (27*(1-x^2))).sub hf using 1 <;>
      (try dsimp only [G, F]) <;> field_simp [hden.ne'] <;> ring
  have hmono : MonotoneOn G (Icc (0 : ℝ) x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) x)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hy' : y ∈ Icc (0 : ℝ) x := interior_subset hy
    have hy1 : y < 1 := hy'.2.trans_lt hx1
    have hdy : 0 < 1-y^2 := by
      nlinarith [mul_pos (sub_pos.mpr hy1) (by linarith [hy'.1] : 0 < 1+y)]
    have hsq : y^2 ≤ x^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy'.2) (add_nonneg hx0 hy'.1)]
    have hquot := div_le_div_of_nonneg_left (pow_nonneg hy'.1 26) hden
      (show 1-x^2 ≤ 1-y^2 by linarith)
    have heq : (y^2)^13 = y^26 := (pow_mul y 2 13).symm
    rw [heq]
    exact sub_nonneg.mpr hquot
  have hg := hmono (show (0 : ℝ) ∈ Icc (0 : ℝ) x from ⟨le_rfl, hx0⟩)
    (show x ∈ Icc (0 : ℝ) x from ⟨hx0, le_rfl⟩) hx0
  have hl := Real.sum_range_le_log_div hx0 hx1 13
  have hG0 : G 0 = 0 := by simp [G, F]
  rw [hG0] at hg
  dsimp only [G, F] at hg
  dsimp only
  constructor
  · linarith only [hl]
  · have he : 2*(x^27/(27*(1-x^2))) = 2*x^27/(27*(1-x^2)) := by ring
    linarith only [hg, he]

/-- Absolute logarithmic error gives both polynomial real-power enclosure directions. -/
theorem rpow_enclosure_of_log_error {B J q e : ℝ}
    (hB : 0 < B) (hJ : 0 < J) (he0 : 0 ≤ e) (he1 : e < 1)
    (herr : |q*Real.log B - Real.log J| ≤ e) :
    (1-e)*J ≤ B^q ∧ B^q ≤ (1/(1-e))*J := by
  let d := q*Real.log B - Real.log J
  have hd : -e ≤ d ∧ d ≤ e := abs_le.mp herr
  have hlow : 1-e ≤ Real.exp (-e) := by linarith [Real.add_one_le_exp (-e)]
  have hepos : 0 < 1-e := sub_pos.mpr he1
  have hu : Real.exp e ≤ 1/(1-e) := by
    apply (le_div_iff₀ hepos).mpr
    calc
      Real.exp e*(1-e) ≤ Real.exp e*Real.exp (-e) :=
        mul_le_mul_of_nonneg_left hlow (Real.exp_pos e).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hvalue : Real.exp d * J = B^q := by
    dsimp only [d]
    rw [Real.exp_sub, Real.exp_log hJ, Real.rpow_def_of_pos hB]
    rw [mul_comm q (Real.log B)]
    field_simp [hJ.ne']
  constructor
  · rw [← hvalue]
    exact mul_le_mul_of_nonneg_right
      (hlow.trans (Real.exp_le_exp.mpr hd.1)) hJ.le
  · rw [← hvalue]
    exact mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hd.2).trans hu) hJ.le

end HlawkaSchatten.AboveExponent.Uniform
