/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! # Actual logarithmic parameters of the fixed upper-ray trial

The parameter is exactly 73/100. Elementary bounds give the rate and
smallness conditions used by the reviewed two-factor argument.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.FixedTrial

noncomputable def increment (p : ℝ) : ℝ := Real.log (1 + (73 / 100 : ℝ) ^ p / 2)
noncomputable def u (p : ℝ) : ℝ := Real.log 2 / p
noncomputable def z (p : ℝ) : ℝ := increment p / p

theorem power_le_third {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (73 / 100 : ℝ) ^ p ≤ 1 / 3 := by
  have h := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 73 / 100) (by norm_num : (73 / 100 : ℝ) ≤ 1)
    (show (4 : ℝ) ≤ p by linarith only [hp])
  exact h.trans (by norm_num)

theorem log_parameter_le : Real.log (73 / 100 : ℝ) ≤ -(3 / 10 : ℝ) := by
  have hr : (73 / 100 : ℝ) ^ (1 / 4 : ℝ) ≤ 37 / 40 := by
    have hh := (Checks.RationalPower.natRat_rpow_le_iff (a:=73) (b:=100) (c:=37) (d:=40)
      (m:=1) (n:=4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! hh using 1 <;> norm_num
  have h := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 73 / 100) (1 / 4 : ℝ))
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 73 / 100)] at h
  linarith only [h, hr]

theorem increment_pos (p : ℝ) : 0 < increment p := by
  unfold increment
  apply Real.log_pos
  have h := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 73 / 100) p
  linarith only [h]

theorem increment_le_half_power (p : ℝ) : increment p ≤ (73 / 100 : ℝ) ^ p / 2 := by
  have hv := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 73 / 100) p
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (73 / 100 : ℝ) ^ p / 2 by linarith)
  dsimp only [increment]
  linarith only [h]

theorem increment_hasDerivAt (p : ℝ) :
    HasDerivAt increment
      ((73 / 100 : ℝ) ^ p * Real.log (73 / 100 : ℝ) / (2 + (73 / 100 : ℝ) ^ p)) p := by
  have ht : HasDerivAt (fun x : ℝ => (73 / 100 : ℝ) ^ x)
      ((73 / 100 : ℝ) ^ p * Real.log (73 / 100 : ℝ)) p := by
    convert! ((hasDerivAt_id p).mul_const (Real.log (73 / 100 : ℝ))).exp using 1 <;>
      simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 73 / 100), id_eq, one_mul, mul_comm] <;> ring
  have hi := (hasDerivAt_const p (1 : ℝ)).add (ht.div_const 2)
  have hv := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 73 / 100) p
  have hn : 1 + (73 / 100 : ℝ) ^ p / 2 ≠ 0 := by positivity
  have hl := hi.log hn
  convert! hl using 1 <;>
    simp only [increment, Pi.add_apply, Pi.div_apply, id_eq, zero_add, one_mul] <;>
    field_simp [hn, show 2 + (73 / 100 : ℝ) ^ p ≠ 0 by positivity] <;> ring

theorem increment_rate {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    p * ((73 / 100 : ℝ) ^ p * Real.log (73 / 100 : ℝ) /
      (2 + (73 / 100 : ℝ) ^ p)) ≤ -increment p := by
  let v := (73 / 100 : ℝ) ^ p
  have hv : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
  have hvl : v ≤ 1 / 3 := power_le_third hp
  have hp0 : 0 < p := by linarith only [hp]
  have hlog := mul_le_mul_of_nonneg_left log_parameter_le hp0.le
  have hpl : p * Real.log (73 / 100 : ℝ) ≤ -(51 / 40 : ℝ) := by
    linarith only [hlog, hp]
  have hs := mul_le_mul_of_nonneg_right hpl hv.le
  have hsq := mul_le_mul_of_nonneg_right hvl hv.le
  have hd : p * (v * Real.log (73 / 100 : ℝ) / (2 + v)) ≤ -v / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show (0 : ℝ) < 2 + v by positivity)).mpr
    nlinarith only [hs, hsq, hv.le]
  exact hd.trans (by simpa only [neg_div] using neg_le_neg (increment_le_half_power p))

theorem parameters_small {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < u p ∧ 0 < z p ∧ 2 * z p + u p < 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hlogpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogle : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    convert! hh using 1 <;> norm_num
  have hf := increment_le_half_power p
  have hv := power_le_third hp
  have hz : z p ≤ 2 / 51 := by
    unfold z
    apply (div_le_iff₀ hp0).mpr
    linarith only [hf, hv, hp]
  have hu : u p ≤ 4 / 17 := by
    unfold u
    apply (div_le_iff₀ hp0).mpr
    linarith only [hlogle, hp]
  exact ⟨div_pos hlogpos hp0, div_pos (increment_pos p) hp0, by linarith only [hz, hu]⟩

end HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
