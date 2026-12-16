/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! The concave positive-power increment used in both scalar bracket signs. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem concave_power_increment {x gamma : ℝ}
    (hx : 0 ≤ x) (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    gamma * x / (1 + x) ≤ (1 + x) ^ gamma - 1 ∧
      (1 + x) ^ gamma - 1 ≤ gamma * x := by
  have hx1 : 0 < 1 + x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hx1
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hx1.ne']
    <;> ring
  rw [heq] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hg0
  have he : 1 + gamma * Real.log (1 + x) ≤ (1 + x) ^ gamma := by
    rw [Real.rpow_def_of_pos hx1]
    simpa only [mul_comm, add_comm] using Real.add_one_le_exp (gamma * Real.log (1 + x))
  have hu := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ x) hg0 hg1
  constructor
  · have hm' : gamma * x / (1 + x) ≤ gamma * Real.log (1 + x) := by
      convert hm using 1 <;> ring
    linarith only [hm', he]
  · linarith only [hu]

/-- All constants are closed rational bounds; the zero increment is included. -/
theorem root_power_increment {r R delta gamma : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 33 / 250) (hR0 : 0 ≤ R) (hR1 : R ≤ 3 / 500)
    (hd0 : 43 / 50 ≤ delta) (hd1 : delta ≤ 1)
    (hg0 : 17 / 27 ≤ gamma) (hg1 : gamma ≤ 13 / 17) :
    (53 / 50 : ℝ) * r * R ≤ delta * ((1 + 2 * r * R) ^ gamma - 1) ∧
      delta * ((1 + 2 * r * R) ^ gamma - 1) ≤ (31 / 20 : ℝ) * r * R := by
  let x : ℝ := 2 * r * R
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (by norm_num) hr0) hR0
  have hx1 : x ≤ 99 / 62500 := by
    have h := mul_le_mul hr1 hR1 hR0 (by norm_num : (0 : ℝ) ≤ 33 / 250)
    dsimp only [x]
    linarith only [h]
  have hxp : 0 < 1 + x := by linarith only [hx0]
  have hd : 0 ≤ delta := le_trans (by norm_num) hd0
  have hg : 0 ≤ gamma := le_trans (by norm_num) hg0
  have hinc := concave_power_increment hx0 hg (by linarith only [hg1])
  have hprod : (43 / 50 : ℝ) * (17 / 27) ≤ delta * gamma :=
    mul_le_mul hd0 hg0 (by norm_num) hd
  have hprodU : delta * gamma ≤ 13 / 17 := by
    have h := mul_le_mul hd1 hg1 hg (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using h
  have hcoeff : (53 / 100 : ℝ) * (1 + x) ≤ delta * gamma := by
    calc
      _ ≤ (53 / 100 : ℝ) * (1 + 99 / 62500) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx1]) (by norm_num)
      _ ≤ (43 / 50 : ℝ) * (17 / 27) := by norm_num
      _ ≤ _ := hprod
  have hlo : (53 / 100 : ℝ) * x ≤ delta * ((1 + x) ^ gamma - 1) := by
    calc
      _ ≤ (delta * gamma * x) / (1 + x) := by
        apply (le_div_iff₀ hxp).mpr
        have h := mul_le_mul_of_nonneg_right hcoeff hx0
        convert h using 1 <;> ring
      _ = delta * (gamma * x / (1 + x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinc.1 hd
  have hhi : delta * ((1 + x) ^ gamma - 1) ≤ (31 / 40 : ℝ) * x := by
    calc
      _ ≤ delta * (gamma * x) := mul_le_mul_of_nonneg_left hinc.2 hd
      _ = (delta * gamma) * x := by ring
      _ ≤ (13 / 17 : ℝ) * x := mul_le_mul_of_nonneg_right hprodU hx0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : (13 / 17 : ℝ) ≤ 31 / 40) hx0
  constructor
  · convert hlo using 1 <;> dsimp only [x] <;> ring
  · convert hhi using 1 <;> dsimp only [x] <;> ring

end HlawkaSchatten.AboveExponent.Uniform
