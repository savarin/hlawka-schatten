/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairCriticalFunction

/-! # The actual unseparated large-pair endpoint function

Its regularity and weighted logarithmic derivative are proved directly
from the actual forward, reverse and denominator responses.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def largePairK1 (p r C κ T : ℝ) : ℝ :=
  T ^ (p - 2) * largePairH p r C T ^ 2 /
    (largePairR p r C κ T * largePairD p r κ T ^ 2)

/-- The actual endpoint function has every finite smoothness order on its positive chart. -/
theorem contDiffAt_largePairK1 (n : ℕ) {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hR : largePairR p r C κ T ≠ 0) (hd : largePairD p r κ T ≠ 0) :
    ContDiffAt ℝ n (largePairK1 p r C κ) T := by
  have hP : ContDiffAt ℝ n (fun t : ℝ => t ^ (p - 2)) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  have hH := contDiffAt_largePairH n (r := r) (C := C) hp hT hT1
  have hRR := contDiffAt_largePairR n (r := r) (C := C) (κ := κ) hp hT hT1
  have hD := contDiffAt_largePairD n (r := r) (κ := κ) hp hT hT1
  have hh := (hP.mul (hH.pow 2)).div (hRR.mul (hD.pow 2))
    (mul_ne_zero hR (pow_ne_zero 2 hd))
  convert! hh using 1

/-- On the original positive chart the endpoint function is strictly positive. -/
theorem largePairK1_pos {p r C κ T : ℝ} (hT : 0 < T)
    (hH : 0 < largePairH p r C T) (hR : 0 < largePairR p r C κ T)
    (hd : 0 < largePairD p r κ T) : 0 < largePairK1 p r C κ T := by
  unfold largePairK1
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hT _) (sq_pos_of_pos hH))
    (mul_pos hR (sq_pos_of_pos hd))

private theorem weighted_product_quotient {t P H R d β dP dH dR dd N M L : ℝ}
    (ht : t ≠ 0) (hR : R ≠ 0) (hd : d ≠ 0)
    (hP : t * dP = β * P) (hH : t * dH = N * H)
    (hRR : t * dR = M * R) (hdd : t * dd = L * d) :
    t * (((dP * H ^ 2 + P * (2 * H * dH)) * (R * d ^ 2) -
      P * H ^ 2 * (dR * d ^ 2 + R * (2 * d * dd))) / (R * d ^ 2) ^ 2) =
      (P * H ^ 2 / (R * d ^ 2)) * (β + 2 * N - M - 2 * L) := by
  have heP : dP = β * P / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hP)
  have heH : dH = N * H / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hH)
  have heR : dR = M * R / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hRR)
  have hed : dd = L * d / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdd)
  rw [heP, heH, heR, hed]
  field_simp [ht, hR, hd]
  <;> ring

/-- The original logarithmic derivative identity uses only the actual responses and slopes. -/
theorem largePairK1_weighted_derivative {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hR : largePairR p r C κ T ≠ 0)
    (hd : 0 < largePairD p r κ T) :
    T * deriv (largePairK1 p r C κ) T =
      largePairK1 p r C κ T * largePairF p r C κ T := by
  have hP := (hasDerivAt_id T).rpow_const (p := p - 2) (Or.inl hT.ne')
  have hHH := (contDiffAt_largePairH 1 (r := r) (C := C) hp hT hT1).differentiableAt_one.hasDerivAt
  have hRR := (contDiffAt_largePairR 1 (r := r) (C := C) (κ := κ) hp hT hT1).differentiableAt_one.hasDerivAt
  have hD := (contDiffAt_largePairD 1 (r := r) (κ := κ) hp hT hT1).differentiableAt_one.hasDerivAt
  have hK := (hP.mul (hHH.pow 2)).div (hRR.mul (hD.pow 2))
    (mul_ne_zero hR (pow_ne_zero 2 hd.ne'))
  change HasDerivAt (largePairK1 p r C κ) _ T at hK
  have hPP : T * ((p - 2) * T ^ (p - 2 - 1)) = (p - 2) * T ^ (p - 2) := by
    calc
      _ = (p - 2) * (T ^ (p - 2 - 1) * T) := by ring
      _ = _ := by rw [← Real.rpow_add_one hT.ne', show p - 2 - 1 + 1 = p - 2 by ring]
  have hNN : T * deriv (largePairH p r C) T = largePairN p r C T * largePairH p r C T := by
    unfold largePairN
    rw [div_mul_cancel₀ _ hH]
  have hMM : T * deriv (largePairR p r C κ) T = largePairM p r C κ T * largePairR p r C κ T := by
    unfold largePairM
    rw [div_mul_cancel₀ _ hR]
  have hLL : T * deriv (largePairD p r κ) T = largePairL p r κ T * largePairD p r κ T :=
    (div_eq_iff hd.ne').1 (largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd)
  rw [hK.deriv]
  dsimp only [largePairK1, largePairF]
  convert! weighted_product_quotient hT.ne' hR hd.ne' hPP hNN hMM hLL using 1 <;>
    simp only [Pi.mul_apply, Pi.pow_apply, pow_one, id_eq] <;> ring

end HlawkaSchatten.AboveExponent
