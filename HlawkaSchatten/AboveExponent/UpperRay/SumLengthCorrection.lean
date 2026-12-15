/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuSecant
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuAnchorsV2
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # Original fixed 50/83 correction decreases on the whole closed upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def sumLengthCorrection (p : ℝ) : ℝ :=
  (50/83:ℝ)^p/(p*((2:ℝ)^(1/p)-1))

private theorem sum_length_root_two_upper {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    (2:ℝ)^(1/p) ≤ 3/2 := by
  have hp0 : 0<p := by linarith only [hp]
  have he : 1/p ≤ (1/2:ℝ) := (div_le_iff₀ hp0).mpr (by linarith only [hp])
  have hm := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
  have hfixed : (2:ℝ)^(1/2:ℝ) ≤ 3/2 := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a:=2) (b:=1) (c:=3) (d:=2) (m:=1) (n:=2)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  exact hm.trans hfixed

theorem sumLengthCorrection_hasDerivAt_neg {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    ∃ d : ℝ, HasDerivAt sumLengthCorrection d p ∧ d<0 := by
  have hp0 : 0<p := by linarith only [hp]
  let z : ℝ := 50/83
  let v : ℝ := (2:ℝ)^(1/p)
  let u : ℝ := Real.log 2/p
  have hz0 : 0<z := by norm_num [z]
  have hv0 : 0<v := Real.rpow_pos_of_pos (by norm_num) _
  have hv1 : 1<v := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp0)
  have hvu : v ≤ 3/2 := sum_length_root_two_upper hp
  have hu0 : 0<u := div_pos (Real.log_pos (by norm_num)) hp0
  have hexp : Real.exp u=v := by
    dsimp only [u,v]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have ht : u≤v-1 := by
    have h := Real.add_one_le_exp u
    rw [hexp] at h
    linarith only [h]
  have hlog : Real.log z ≤ -(33/83:ℝ) := by
    have h := Real.log_le_sub_one_of_pos hz0
    norm_num [z] at h ⊢
    exact h
  have hpl : p*Real.log z ≤ -(3/2:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog hp0.le
    linarith only [h,hp]
  have hux : u*v ≤ (3/2:ℝ)*(v-1) :=
    (mul_le_mul_of_nonneg_left hvu hu0.le).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤3/2))
  have hbad : (p*Real.log z-1)*(v-1)+u*v<0 := by
    have h := mul_le_mul_of_nonneg_right (show p*Real.log z-1≤-(5/2:ℝ) by linarith only [hpl])
      (sub_pos.mpr hv1).le
    nlinarith only [h,hux,hv1]
  have hnum : HasDerivAt (fun x : ℝ => z^x) (z^p*Real.log z) p := by
    convert! ((hasDerivAt_id p).mul_const (Real.log z)).exp using 1 <;>
      simp only [Real.rpow_def_of_pos hz0,id_eq,one_mul,mul_comm]
  have hroot : HasDerivAt (fun x : ℝ => (2:ℝ)^(1/x))
      (-Real.log 2*v/p^2) p := by
    have h := (((hasDerivAt_const p (1:ℝ)).div (hasDerivAt_id p) hp0.ne').const_mul (Real.log 2)).exp
    convert! h using 1 <;>
      simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Pi.div_apply,id_eq,
        Pi.mul_apply,zero_mul,one_mul,zero_sub]
    all_goals simp only [v,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm] <;>
      field_simp [hp0.ne'] <;> ring
  have hden := (hasDerivAt_id p).fun_mul (hroot.sub_const 1)
  have hd := hnum.div hden (mul_pos hp0 (sub_pos.mpr hv1)).ne'
  let d : ℝ := ((z^p*Real.log z)*(p*(v-1))-
    z^p*((v-1)+p*(-Real.log 2*v/p^2)))/(p*(v-1))^2
  have hder : HasDerivAt sumLengthCorrection d p := by
    convert! hd using 1 <;>
      simp only [sumLengthCorrection,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq,one_mul,z,v,d]
  refine ⟨d,hder,?_⟩
  have he : (z^p*Real.log z)*(p*(v-1))-z^p*((v-1)+p*(-Real.log 2*v/p^2)) =
      z^p*((p*Real.log z-1)*(v-1)+u*v) := by
    dsimp only [u]
    field_simp [hp0.ne']
    ring
  dsimp only [d]
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hz0 p) hbad)
    (sq_pos_of_ne_zero (mul_pos hp0 (sub_pos.mpr hv1)).ne')

theorem sumLengthCorrection_antitone :
    AntitoneOn sumLengthCorrection (Ici (17/4:ℝ)) := by
  apply (strictAntiOn_of_deriv_neg (convex_Ici (17/4:ℝ)) ?_ ?_).antitoneOn
  · intro p hp
    obtain ⟨d,hd,_⟩ := sumLengthCorrection_hasDerivAt_neg hp
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨d,hd,hneg⟩ := sumLengthCorrection_hasDerivAt_neg (interior_subset hp)
    rwa [hd.deriv]

end HlawkaSchatten.AboveExponent.UpperRay
