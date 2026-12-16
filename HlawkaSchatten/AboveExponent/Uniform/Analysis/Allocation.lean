/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

/-! Exact physical units and allocation from the three cleared uniform polynomial tests. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def uniformAllocationMass (u z mo hcap : ℝ) : ℝ :=
  (2 * mo * z - hcap ^ 2) / (u * z)

theorem uniform_allocation_input {u z md mo tau tcap : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hmd : 0 < md) (hmo : 0 < mo)
    (htau : 0 ≤ tau) (hcap : tau ≤ tcap)
    (hpaid : 2 * md * mo * z > 2 * mo + md * tcap ^ 2) :
    1 / (md / u) + tau ^ 2 / (2 * (mo / u)) < u * z := by
  have hsq : tau ^ 2 ≤ tcap ^ 2 := pow_le_pow_left₀ htau hcap 2
  have hnum : 2 * mo + md * tau ^ 2 < 2 * md * mo * z :=
    (add_le_add (le_refl (2 * mo)) (mul_le_mul_of_nonneg_left hsq hmd.le)).trans_lt hpaid
  have hf : (2 * mo + md * tau ^ 2) / (2 * md * mo) < z :=
    (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hmd) hmo)).mpr (by nlinarith only [hnum])
  have h := mul_lt_mul_of_pos_left hf hu
  convert h using 1 <;> field_simp [hu.ne', hmd.ne', hmo.ne'] <;> ring

theorem uniform_allocation_mass_pos {u z mo hcap : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hm : 0 < 2 * mo * z - hcap ^ 2) :
    0 < uniformAllocationMass u z mo hcap := div_pos hm (mul_pos hu hz)

theorem uniform_allocation_skew {u z mo h hcap : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hh : 0 ≤ h) (hhcap : h ≤ hcap) :
    h ^ 2 / (u * z) + uniformAllocationMass u z mo hcap ≤ 2 * (mo / u) := by
  have hsq : h ^ 2 ≤ hcap ^ 2 := pow_le_pow_left₀ hh hhcap 2
  have h := add_le_add (div_le_div_of_nonneg_right hsq (mul_pos hu hz).le)
    (le_refl (uniformAllocationMass u z mo hcap))
  have heq : hcap ^ 2 / (u * z) + uniformAllocationMass u z mo hcap = 2 * (mo / u) := by
    dsimp only [uniformAllocationMass]
    field_simp [hu.ne', hz.ne']
    <;> ring
  exact h.trans_eq heq

theorem uniform_allocation_reserve {u z mo mw hcap : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hmw : 0 < mw)
    (hm : 0 < 2 * mo * z - hcap ^ 2)
    (hpaid : (4 * z * mw - 3) * (2 * mo * z - hcap ^ 2) > 4 * z * mw) :
    (3 / 2 : ℝ) / (mw / u) + 2 / uniformAllocationMass u z mo hcap < 2 * (u * z) := by
  let m : ℝ := 2 * mo * z - hcap ^ 2
  have hclear : 3 * m + 4 * z * mw < (2 * z) * (2 * mw * m) := by
    dsimp only [m]
    nlinarith only [hpaid]
  have hfrac : (3 * m + 4 * z * mw) / (2 * mw * m) < 2 * z :=
    (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hmw) hm)).mpr hclear
  have h := mul_lt_mul_of_pos_left hfrac hu
  have hmne : m ≠ 0 := hm.ne'
  change 0 < m at hm
  dsimp only [uniformAllocationMass]
  dsimp only [m] at h hmne
  convert h using 1 <;>
    field_simp [hu.ne', hz.ne', hmw.ne', hmne] <;> ring

/-- The second reciprocal is strictly larger; the original minimum therefore equals the first. -/
theorem uniform_allocation_coefficient {u z mo mw hcap : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hmw : 0 < mw)
    (hm : 0 < 2 * mo * z - hcap ^ 2)
    (hpaid : (4 * z * mw - 3) * (2 * mo * z - hcap ^ 2) > 4 * z * mw) :
    min (1 / (2 * (u * z)))
      (1 / ((3 / 2 : ℝ) / (mw / u) + 2 / uniformAllocationMass u z mo hcap)) =
      1 / (2 * (u * z)) := by
  have hM := uniform_allocation_mass_pos hu hz hm
  have hden : 0 < (3 / 2 : ℝ) / (mw / u) + 2 / uniformAllocationMass u z mo hcap :=
    add_pos (div_pos (by norm_num) (div_pos hmw hu)) (div_pos (by norm_num) hM)
  exact min_eq_left (one_div_le_one_div_of_le hden
    (uniform_allocation_reserve hu hz hmw hm hpaid).le)

end HlawkaSchatten.AboveExponent.Uniform
