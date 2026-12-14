/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherSupportCells

/-!
# The original uniform high one-positive-column scalar envelope

The fixed114 comparisons pay all closed x and i intervals, then the
entire t ray and every exponent below the original row's upper exponent.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- Each of the two original i endpoints is paid for every real x in the closed unit interval. -/
theorem support_endpoint_uniform (row : Fin 6) (side : Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let P := parameterAt row
    let i := supportSideI row side
    let rho := (P.L : ℝ) - ((P.k : ℝ) - (i : ℝ)) * (1 - x)
    positiveColumnSupport (P.U : ℝ) x (((P.k : ℝ) - (i : ℝ)) * (1 - x)) ≤
      1 - (P.L : ℝ) + (P.D : ℝ) + rho * x +
        (1 - rho * x) * ((i : ℝ) / ((P.h : ℝ) * (P.U : ℝ))) := by
  let P := parameterAt row
  let i := supportSideI row side
  let Q := P.h * P.U
  let A := (1 - i / Q) * (P.k - i)
  let B := (1 - i / Q) * (P.L - P.k + i)
  let C := 1 - P.L + P.D + i / Q
  let f := fun t : ℝ => positiveColumnSupport (P.U : ℝ) t (((P.k - i : ℚ) : ℝ) * (1 - t))
  have hP := support_parameter_domain row
  have hu : (1 : ℝ) < P.U := by exact_mod_cast hP.1
  have hk : 0 < P.k := hP.2.2.1.trans hP.2.2.2.1
  have hk1 : P.k < 1 := hP.2.2.2.2.1.trans_lt hP.2.2.2.2.2.1
  have hi : 0 ≤ i ∧ i ≤ P.k := by
    cases side
    · exact ⟨le_rfl, hk.le⟩
    · exact ⟨hP.2.2.1.le, hP.2.2.2.1.le⟩
  have hki : ((P.k - i : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast sub_nonneg.mpr hi.2
    · exact_mod_cast (show P.k - i ≤ 1 by linarith only [hk1, hi.1])
  have hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := positiveColumnSupport_affine_convex hu hki
  rcases support_cells_cover side x hx with ⟨ab, hab, hax, hxb⟩
  rcases support_cell_metadata row side ab hab with ⟨hcell, hna, hnb⟩
  have hw : 0 ≤ ab.2 - ab.1 := (sub_pos.mpr hcell.2.1).le
  have hna' := support_node_quadratic_reserve row side ab.1 (ab.2 - ab.1) hw hna
  have hnb' := support_node_quadratic_reserve row side ab.2 (ab.2 - ab.1) hw hnb
  dsimp only at hna' hnb'
  have ha : f (ab.1 : ℝ) ≤ (A : ℝ) * (ab.1 : ℝ) ^ 2 + (B : ℝ) * (ab.1 : ℝ) + (C : ℝ) -
      (A : ℝ) * ((ab.2 : ℝ) - (ab.1 : ℝ)) ^ 2 / 4 := by
    dsimp only [f, A, B, C, Q]
    push_cast at hna' ⊢
    exact hna'
  have hb : f (ab.2 : ℝ) ≤ (A : ℝ) * (ab.2 : ℝ) ^ 2 + (B : ℝ) * (ab.2 : ℝ) + (C : ℝ) -
      (A : ℝ) * ((ab.2 : ℝ) - (ab.1 : ℝ)) ^ 2 / 4 := by
    dsimp only [f, A, B, C, Q]
    push_cast at hnb' ⊢
    exact hnb'
  have ha0 : (0 : ℝ) ≤ ab.1 := by exact_mod_cast hcell.1
  have hb1 : (ab.2 : ℝ) ≤ 1 := by exact_mod_cast hcell.2.2
  have hfab : ConvexOn ℝ (Set.Icc (ab.1 : ℝ) (ab.2 : ℝ)) f := hf.subset
    (fun y hy => ⟨ha0.trans hy.1, hy.2.trans hb1⟩) (convex_Icc _ _)
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast support_quadratic_coefficient_nonneg row side
  have hwhole := convex_le_quadratic_of_endpoint_reserve hfab hA ha hb ⟨hax, hxb⟩
  calc
    _ = f x := by dsimp only [f]; push_cast; rfl
    _ ≤ (A : ℝ) * x ^ 2 + (B : ℝ) * x + (C : ℝ) := hwhole
    _ = _ := by dsimp only [A, B, C, Q]; push_cast; ring

/-- Original estimate(7), with all finite comparisons and both closed interpolations discharged. -/
theorem oneT_uniform_scalar_envelope (row : Fin 6) {s x i t : ℝ}
    (hs : 1 < s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hi : i ∈ Set.Icc (0 : ℝ) ((parameterAt row).v : ℝ))
    (hxt : x ≤ t) :
    let P := parameterAt row
    let rho := (P.L : ℝ) - ((P.k : ℝ) - i) * (1 - x)
    positiveColumnResponse s x t ≤ 1 - (P.L : ℝ) + (P.D : ℝ) + rho * x +
      ((P.L : ℝ) - rho) * t + (1 - rho * x) * (i / ((P.h : ℝ) * (P.U : ℝ))) := by
  let P := parameterAt row
  have hP := support_parameter_domain row
  have hu : (1 : ℝ) < P.U := by exact_mod_cast hP.1
  have hk0 : 0 < P.k := hP.2.2.1.trans hP.2.2.2.1
  have hk1 : P.k < 1 := hP.2.2.2.2.1.trans_lt hP.2.2.2.2.2.1
  have hk : (P.k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hk0.le, by exact_mod_cast hk1.le⟩
  have hv : (P.v : ℝ) ∈ Set.Icc (0 : ℝ) (P.k : ℝ) :=
    ⟨by exact_mod_cast hP.2.2.1.le, by exact_mod_cast hP.2.2.2.1.le⟩
  have hQ : (0 : ℝ) < (P.h : ℝ) * (P.U : ℝ) := by
    exact_mod_cast (mul_pos hP.2.1 (zero_lt_one.trans hP.1))
  have h0 := support_endpoint_uniform row false hx
  have hv' := support_endpoint_uniform row true hx
  simp only [supportSideI, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, sub_zero] at h0 hv'
  have hGi := oneT_support_interpolate_i (L := (P.L : ℝ)) (gap := (P.D : ℝ))
    (Q := (P.h : ℝ) * (P.U : ℝ)) hu hx hk hv hQ
    (by convert! h0 using 1 <;> simp only [P, sub_zero])
    (by convert! hv' using 1 <;> simp only [P]) i hi
  have hik : i ≤ (P.k : ℝ) := hi.2.trans hv.2
  have hH : ((P.k : ℝ) - i) * (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hik) (sub_nonneg.mpr hx.2)
    · have hh := mul_le_mul_of_nonneg_left (by linarith only [hx.1] : 1 - x ≤ 1)
        (sub_nonneg.mpr hik)
      nlinarith only [hh, hk.2, hi.1]
  have hsupport := positiveColumnResponse_le_support hu hx hH hxt
  have hmono := positiveColumnResponse_mono_exponent hs hsU hx hxt
  dsimp only
  nlinarith only [hGi, hsupport, hmono]

end HlawkaSchatten.AboveExponent.Checks.HighFinal
