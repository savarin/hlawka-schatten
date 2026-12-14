/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTSupportConvexity

/-!
# Original scalar-support interpolation

The quadratic endpoint reserve pays every interior x. The second
parameter is paid by the original convex-left/concave-right argument.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- A quadratic chord reserve at both endpoints pays an entire closed interval. -/
theorem convex_le_quadratic_of_endpoint_reserve {f : ℝ → ℝ} {a b A B C x : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hA : 0 ≤ A)
    (ha : f a ≤ A * a ^ 2 + B * a + C - A * (b - a) ^ 2 / 4)
    (hb : f b ≤ A * b ^ 2 + B * b + C - A * (b - a) ^ 2 / 4)
    (hx : x ∈ Set.Icc a b) : f x ≤ A * x ^ 2 + B * x + C := by
  have hab : a ≤ b := hx.1.trans hx.2
  rcases eq_or_lt_of_le hab with he | he
  · subst b
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst x
    simpa using ha
  · have hd : 0 < b - a := sub_pos.mpr he
    let theta := (b - x) / (b - a)
    let eta := (x - a) / (b - a)
    let E := A * (b - a) ^ 2 / 4
    let R := fun t : ℝ => A * t ^ 2 + B * t + C
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hx.2) hd.le
    have het : 0 ≤ eta := div_nonneg (sub_nonneg.mpr hx.1) hd.le
    have hsum : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have hpoint : theta * a + eta * b = x := by
      dsimp only [theta, eta]
      field_simp [hd.ne']
      <;> ring
    have hconv := hf.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht het hsum
    simp only [smul_eq_mul, hpoint] at hconv
    have hbound : f x ≤ theta * (R a - E) + eta * (R b - E) :=
      hconv.trans (add_le_add (mul_le_mul_of_nonneg_left ha ht) (mul_le_mul_of_nonneg_left hb het))
    have hchord : theta * R a + eta * R b - R x = A * (x - a) * (b - x) := by
      dsimp only [theta, eta, R]
      field_simp [hd.ne']
      <;> ring
    have hproduct : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
      nlinarith only [sq_nonneg (2 * x - a - b)]
    have hscaled := mul_le_mul_of_nonneg_left hproduct hA
    have hid : theta * (R a - E) + eta * (R b - E) =
        R x + A * (x - a) * (b - x) - E := by
      calc
        _ = (theta * R a + eta * R b) - (theta + eta) * E := by ring
        _ = _ := by rw [hsum]; nlinarith only [hchord]
    rw [hid] at hbound
    change f x ≤ R x
    dsimp only [E] at hbound
    nlinarith only [hbound, hscaled]

/-- The original i=0,v support inequalities cover every i between them. -/
theorem oneT_support_interpolate_i {u x k v L gap Q : ℝ} (hu : 1 < u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) k) (hQ : 0 < Q) :
    let R := fun i : ℝ => 1 - L + gap + (L - (k - i) * (1 - x)) * x +
      (1 - (L - (k - i) * (1 - x)) * x) * (i / Q)
    positiveColumnSupport u x (k * (1 - x)) ≤ R 0 →
    positiveColumnSupport u x ((k - v) * (1 - x)) ≤ R v →
    ∀ i ∈ Set.Icc (0 : ℝ) v, positiveColumnSupport u x ((k - i) * (1 - x)) ≤ R i := by
  dsimp only
  intro h0 hv' i hi
  let R := fun i : ℝ => 1 - L + gap + (L - (k - i) * (1 - x)) * x +
    (1 - (L - (k - i) * (1 - x)) * x) * (i / Q)
  change positiveColumnSupport u x (k * (1 - x)) ≤ R 0 at h0
  change positiveColumnSupport u x ((k - v) * (1 - x)) ≤ R v at hv'
  change positiveColumnSupport u x ((k - i) * (1 - x)) ≤ R i
  rcases eq_or_lt_of_le hv.1 with he | he
  · have hi0 : i = 0 := by linarith only [hi.1, hi.2, he]
    subst i
    simpa only [sub_zero] using h0
  · let theta := (v - i) / v
    let eta := i / v
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hi.2) he.le
    have het : 0 ≤ eta := div_nonneg hi.1 he.le
    have hsum : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [he.ne']; ring
    have hH (j : ℝ) (hj : j ∈ Set.Icc (0 : ℝ) k) : (k - j) * (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hj.2) (sub_nonneg.mpr hx.2)
      · have hh := mul_le_mul_of_nonneg_left (by linarith only [hx.1] : 1 - x ≤ 1)
          (sub_nonneg.mpr hj.2)
        nlinarith only [hh, hj.1, hk.2]
    have hc := positiveColumnSupport_convex_mix hu hx hx
      (by simpa only [sub_zero] using hH 0 ⟨le_rfl, hk.1⟩) (hH v hv) ht het hsum
    have hxx : theta * x + eta * x = x := by
      calc
        _ = (theta + eta) * x := by ring
        _ = _ := by rw [hsum, one_mul]
    have hHH : theta * (k * (1 - x)) + eta * ((k - v) * (1 - x)) = (k - i) * (1 - x) := by
      dsimp only [theta, eta]
      field_simp [he.ne']
      <;> ring
    rw [hxx, hHH] at hc
    have hcost := add_le_add (mul_le_mul_of_nonneg_left h0 ht) (mul_le_mul_of_nonneg_left hv' het)
    have hgap : R i - (theta * R 0 + eta * R v) = (x * (1 - x) / Q) * i * (v - i) := by
      dsimp only [R, theta, eta]
      field_simp [he.ne', hQ.ne']
      <;> ring
    have hgap0 := mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hQ.le) hi.1) (sub_nonneg.mpr hi.2)
    have hconc : theta * R 0 + eta * R v ≤ R i := by nlinarith only [hgap, hgap0]
    exact hc.trans (hcost.trans hconc)

end HlawkaSchatten.AboveExponent
