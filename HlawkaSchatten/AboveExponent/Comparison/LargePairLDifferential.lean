/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairChart

/-! # The differential identity of the actual large-pair denominator slope

The numerator is constant while T varies. The identity includes a zero
numerator; neither L nor the reference parameter is divided out.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem reciprocal_product_rule {t S d n ds dd a s L : ℝ}
    (ht : t ≠ 0) (hS : S ≠ 0) (hd : d ≠ 0) (hL : L = n / (t * S * d))
    (hds : t * ds = -s * a * S) (hdd : t * dd = L * d) :
    t * ((0 * (t * S * d) - n * ((1 * S + t * ds) * d + t * S * dd)) /
      (t * S * d) ^ 2) = L * (s * a - 1 - L) := by
  have heS : ds = (-s * a * S) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hds)
  have hed : dd = (L * d) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdd)
  rw [heS, hed, hL]
  field_simp [ht, hS, hd]
  <;> ring

/-- The original logarithmic ODE holds for L defined from the actual chart functions. -/
theorem largePairL_differential {p r κ T : ℝ} (hp : 0 < p)
    (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    T * deriv (largePairL p r κ) T =
      largePairL p r κ T *
        ((p - 1) * (T ^ p / (1 - T ^ p)) - 1 - largePairL p r κ T) := by
  let b := largePairB p T
  let db := -T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1)
  let ds := db * (p - 1) * b ^ (p - 1 - 1)
  let dd := (1 + T ^ p / (1 - T ^ p)) * κ * largePairV p r T / T
  have hb : 0 < b := largePairB_pos hp hT hT1
  have hS : 0 < b ^ (p - 1) := Real.rpow_pos_of_pos hb _
  have hB := hasDerivAt_largePairB hp hT hT1
  have hpow := hB.rpow_const (p := p - 1) (Or.inl hb.ne')
  have hD := hasDerivAt_largePairD (r := r) (κ := κ) hp hT hT1
  have hden := ((hasDerivAt_id T).mul hpow).mul hD
  have hn := (hasDerivAt_const T (κ * r)).div hden (mul_ne_zero (mul_ne_zero hT.ne' hS.ne') hd.ne')
  have hderiv : deriv (largePairL p r κ) T =
      (0 * (T * b ^ (p - 1) * largePairD p r κ T) -
        κ * r * ((1 * b ^ (p - 1) + T * ds) * largePairD p r κ T +
          T * b ^ (p - 1) * dd)) / (T * b ^ (p - 1) * largePairD p r κ T) ^ 2 := by
    convert! hn.deriv using 1 <;> dsimp [largePairL, b, db, ds, dd, id_eq]
  have hblog := largePairB_log_derivative hp hT hT1
  rw [hB.deriv] at hblog
  have hds : T * ds = -(p - 1) * (T ^ p / (1 - T ^ p)) * b ^ (p - 1) := by
    dsimp only [ds]
    calc
      T * (db * (p - 1) * b ^ (p - 1 - 1)) =
          (p - 1) * b ^ (p - 1 - 1) * (T * db) := by ring
      _ = (p - 1) * b ^ (p - 1 - 1) * (-(T ^ p / (1 - T ^ p)) * b) := by
        rw [show T * db = -(T ^ p / (1 - T ^ p)) * b from hblog]
      _ = -(p - 1) * (T ^ p / (1 - T ^ p)) * (b ^ (p - 1 - 1) * b) := by ring
      _ = _ := by
        rw [← Real.rpow_add_one hb.ne', show p - 1 - 1 + 1 = p - 1 by ring]
  have hdd : T * dd = largePairL p r κ T * largePairD p r κ T := by
    have he := largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd
    rw [hD.deriv] at he
    exact (div_eq_iff hd.ne').1 he
  rw [hderiv]
  exact reciprocal_product_rule hT.ne' hS.ne' hd.ne' rfl hds hdd

end HlawkaSchatten.AboveExponent
