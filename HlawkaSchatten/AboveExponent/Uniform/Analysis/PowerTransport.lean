/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LogBridge

/-! The two real implications used after the finite logarithmic residual checks. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

/-- The finite midpoint enclosure and rational center pay the absolute logarithmic error. -/
theorem log_error_of_center_and_residual
    {H L DH DL : ℝ → ℝ} {b R i j c d : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, b ≤ H x)
    (hdH : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (DH x) x)
    (hdL : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt L (DL x) x)
    (hres : ∀ x ∈ Icc (0 : ℝ) 1, |DH x - H x * DL x| ≤ R)
    (hlogLo : i ≤ Real.log (H (1 / 2))) (hlogHi : Real.log (H (1 / 2)) ≤ j)
    (hcLo : i - d ≤ c) (hcHi : c ≤ j + d)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Real.log (H x) - (L x - L (1 / 2) + c)| ≤ R/(2*b) + j-i+d := by
  have hmid := log_midpoint_error_of_residual hb hR hH hdH hdL hres hx
  have hcenter : |Real.log (H (1 / 2)) - c| ≤ j-i+d :=
    abs_le.mpr ⟨by linarith only [hlogLo, hcHi], by linarith only [hlogHi, hcLo]⟩
  calc
    _ = |((Real.log (H x) - L x) - (Real.log (H (1 / 2)) - L (1 / 2))) +
        (Real.log (H (1 / 2)) - c)| := by congr 1; ring
    _ ≤ |(Real.log (H x) - L x) - (Real.log (H (1 / 2)) - L (1 / 2))| +
        |Real.log (H (1 / 2)) - c| := abs_add_le _ _
    _ ≤ R/(2*b) + (j-i+d) := add_le_add hmid hcenter
    _ = _ := by ring

/-- The signed log residual is paid before division by the positive exponent denominator. -/
theorem log_power_error_of_approximations
    {B J E F LB LJ eB eJ R f e : ℝ}
    (hF : 0 < f) (hfF : f ≤ F)
    (heB : 0 ≤ eB) (heJ : 0 ≤ eJ) (hR : 0 ≤ R)
    (hB : |Real.log B - LB| ≤ eB) (hJ : |Real.log J - LJ| ≤ eJ)
    (hres : |E*LB - F*LJ| ≤ R)
    (hpaid : (R + eB * |E| + eJ * |F|)/f ≤ e) :
    |(E/F)*Real.log B - Real.log J| ≤ e := by
  have hFp : 0 < F := hF.trans_le hfF
  have hnum : |E*Real.log B - F*Real.log J| ≤ R + eB * |E| + eJ * |F| := by
    calc
      _ = |(E*LB - F*LJ) + E*(Real.log B - LB) - F*(Real.log J - LJ)| := by
        congr 1 <;> ring
      _ = |((E*LB - F*LJ) + E*(Real.log B - LB)) + (-(F*(Real.log J - LJ)))| := rfl
      _ ≤ |(E*LB - F*LJ) + E*(Real.log B - LB)| + |-(F*(Real.log J - LJ))| := abs_add_le _ _
      _ ≤ |E*LB - F*LJ| + |E*(Real.log B - LB)| + |F*(Real.log J - LJ)| := by
        rw [abs_neg]
        exact add_le_add
          (abs_add_le (E * LB - F * LJ) (E * (Real.log B - LB)))
          (le_refl |F * (Real.log J - LJ)|)
      _ = |E*LB - F*LJ| + |E| * |Real.log B - LB| + |F| * |Real.log J - LJ| := by
        rw [abs_mul, abs_mul]
      _ ≤ R + |E| * eB + |F| * eJ :=
        add_le_add (add_le_add hres (mul_le_mul_of_nonneg_left hB (abs_nonneg E)))
          (mul_le_mul_of_nonneg_left hJ (abs_nonneg F))
      _ = _ := by ring
  have hnonneg : 0 ≤ R + eB * |E| + eJ * |F| := by positivity
  have heq : (E/F)*Real.log B - Real.log J = (E*Real.log B-F*Real.log J)/F := by
    field_simp [hFp.ne'] <;> ring
  rw [heq, abs_div, abs_of_pos hFp]
  exact ((div_le_div_of_nonneg_right hnum hFp.le).trans
    (div_le_div_of_nonneg_left hnonneg hF hfF)).trans hpaid

/-- Complete real-power transport from the two log errors and the finite signed residual payment. -/
theorem rpow_enclosure_of_approximations
    {B J E F LB LJ eB eJ R f e : ℝ}
    (hBpos : 0 < B) (hJpos : 0 < J) (hf : 0 < f) (hfF : f ≤ F)
    (heB : 0 ≤ eB) (heJ : 0 ≤ eJ) (hR : 0 ≤ R) (he0 : 0 ≤ e) (he1 : e < 1)
    (hB : |Real.log B - LB| ≤ eB) (hJ : |Real.log J - LJ| ≤ eJ)
    (hres : |E * LB - F * LJ| ≤ R) (hpaid : (R + eB * |E| + eJ * |F|) / f ≤ e) :
    (1-e)*J ≤ B^(E/F) ∧ B^(E/F) ≤ (1/(1-e))*J :=
  rpow_enclosure_of_log_error hBpos hJpos he0 he1
    (log_power_error_of_approximations hf hfF heB heJ hR hB hJ hres hpaid)

end HlawkaSchatten.AboveExponent.Uniform
