/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Signed small-pair estimate

The proof includes zero and diagonal endpoints, both signs, and the
closed exponent joins. All scalar support bounds are discharged internally.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

private theorem small_remainder_scale {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c)
    (x y : ℝ) : powerRemainder p (c * x) (c * y) = c ^ (p - 2) * powerRemainder p x y := by
  unfold powerRemainder
  calc
    _ = (p - 1) * ∫ t in (0 : ℝ)..1,
        c ^ (p - 2) * ((1 - t) * |y + t * (x - y)| ^ (p - 2)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only
      rw [show c * y + t * (c * x - c * y) = c * (y + t * (x - y)) by ring,
        abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

private theorem small_remainder_mono {p a b y : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : 0 ≤ y) :
    powerRemainder p a y ≤ powerRemainder p b y := by
  have hi (z : ℝ) : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |y + t * (z - y)| ^ (p - 2)) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi a) (hi b)
  intro t ht
  have ha' : 0 ≤ y + t * (a - y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hy, mul_nonneg ht.1 ha]
  have hb' : 0 ≤ y + t * (b - y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hy,
      mul_nonneg ht.1 (le_trans ha hab)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  rw [abs_of_nonneg ha', abs_of_nonneg hb']
  apply Real.rpow_le_rpow ha' _ (by linarith)
  nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hab)]

private theorem small_rpow_mul_one {y a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) :
    y ^ a * y = y ^ (a + 1) := by
  by_cases hy0 : y = 0
  · simp only [hy0, Real.zero_rpow ha.ne', zero_mul,
      Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
  · have hyP : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    calc
      _ = y ^ a * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := (Real.rpow_add hyP a 1).symm

private theorem small_negative_forward {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 + y) ^ 2 * powerRemainder p (-y) 1 = y ^ p + (p - 1) + p * y := by
  have h := abs_rpow_eq_linear_add_powerRemainder hp (-y) 1
  simp only [abs_neg, abs_of_nonneg hy, abs_one, Real.one_rpow, one_mul] at h
  nlinarith only [h]

private theorem small_negative_reverse {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 + y) ^ 2 * powerRemainder p 1 (-y) =
      1 + p * y ^ (p - 1) + (p - 1) * y ^ p := by
  have hy1 : y ^ (p - 2) * y = y ^ (p - 1) := by
    convert! small_rpow_mul_one hy (show 0 < p - 2 by linarith) using 1 <;> congr 1 <;> ring
  have hy2 : y ^ (p - 1) * y = y ^ p := by
    convert! small_rpow_mul_one hy (show 0 < p - 1 by linarith) using 1 <;> congr 1 <;> ring
  have h := abs_rpow_eq_linear_add_powerRemainder hp 1 (-y)
  simp only [abs_one, abs_neg, abs_of_nonneg hy, Real.one_rpow] at h
  have hlin : p * (y ^ (p - 2) * -y) * (1 - -y) =
      -p * y ^ (p - 1) - p * y ^ p := by
    have he : y ^ (p - 2) * -y = -(y ^ (p - 1)) := by nlinarith only [hy1]
    rw [he]
    calc
      _ = -p * y ^ (p - 1) - p * (y ^ (p - 1) * y) := by ring
      _ = _ := by rw [hy2]
  rw [hlin] at h
  nlinarith only [h]

private theorem small_negative_forward_le {p y : ℝ} (hp : 2 < p)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) : powerRemainder p (-y) 1 ≤ (p - 1) / p := by
  have hp0 : 0 < p := by linarith
  have hyp : y ^ p ≤ y ^ 2 := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge' hy hy1 (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) ≤ p)
  have hnum : y ^ p + (p - 1) + p * y ≤ (p - 1) * (1 + y) ^ 2 := by
    nlinarith only [hyp, mul_nonneg (show 0 ≤ p - 2 by linarith) hy,
      mul_nonneg (show 0 ≤ p - 2 by linarith) (sq_nonneg y)]
  have hd : 0 < p * (1 + y) ^ 2 := mul_pos hp0 (sq_pos_of_pos (by linarith))
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [small_negative_forward hp hy]
  have he : p * (1 + y) ^ 2 * ((p - 1) / p) = (p - 1) * (1 + y) ^ 2 := by
    field_simp [hp0.ne'] <;> ring
  rw [he]
  exact hnum

private theorem small_negative_reverse_low {p y : ℝ} (hp : 2 < p)
    (hpU : p ≤ 17 / 5) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (7 / 4 : ℝ) * p * powerRemainder p 1 (-y) := by
  have hN : 0 ≤ (p - 1) * y ^ p :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hy _)
  have hnum : (1 + y) ^ 2 ≤
      (7 / 4 : ℝ) * (1 + p * y ^ (p - 1) + (p - 1) * y ^ p) := by
    by_cases hp3 : p ≤ 3
    · have hyP : y ^ 2 ≤ y ^ (p - 1) := by
        simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_ge' hy hy1
            (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ 2 by linarith)
      have hpy : 2 * y ^ 2 ≤ p * y ^ (p - 1) := by
        calc
          _ ≤ p * y ^ 2 := mul_le_mul_of_nonneg_right hp.le (sq_nonneg y)
          _ ≤ _ := mul_le_mul_of_nonneg_left hyP (by linarith)
      nlinarith only [hpy, hN, sq_nonneg (y - 2 / 5)]
    · have hyP : y ^ 3 ≤ y ^ (p - 1) := by
        simpa only [Real.rpow_ofNat] using
          Real.rpow_le_rpow_of_exponent_ge' hy hy1
            (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ (3 : ℝ) by linarith)
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy _
      have hpy : (16 / 7 : ℝ) * y ^ 3 ≤ p * y ^ (p - 1) := by
        calc
          _ ≤ p * y ^ 3 := mul_le_mul_of_nonneg_right (by linarith : (16 / 7 : ℝ) ≤ p) hy3
          _ ≤ _ := mul_le_mul_of_nonneg_left hyP (by linarith)
      have hpoly : 0 ≤ (2 * y - 1) ^ 2 * (3 + 4 * y) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith only [hpy, hN, hpoly]
  have he := small_negative_reverse hp hy
  have hd : 0 < (1 + y) ^ 2 := sq_pos_of_pos (by linarith)
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [he, hnum]

private theorem small_negative_reverse_high {p y : ℝ} (hp : 2 < p)
    (hpL : 17 / 5 ≤ p) (hpU : p ≤ 17 / 4) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (17 / 8 : ℝ) * p * powerRemainder p 1 (-y) := by
  have hN : 0 ≤ (p - 1) * y ^ p :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hy _)
  have hyP : y ^ 4 ≤ y ^ (p - 1) := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_ge' hy hy1
        (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ (4 : ℝ) by linarith)
  have hpy : (34 / 5 : ℝ) * y ^ 4 ≤ (17 / 8 : ℝ) * p * y ^ (p - 1) := by
    calc
      _ ≤ (17 / 8 : ℝ) * p * y ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy 4)
      _ ≤ _ := mul_le_mul_of_nonneg_left hyP (by nlinarith only [hpL])
  have hpoly : (1 + y) ^ 2 ≤ 2 + (34 / 5 : ℝ) * y ^ 4 := by
    by_cases hyS : y ≤ 3 / 5
    · have hs : 4 / 25 ≤ (1 - y) ^ 2 := by nlinarith only [hyS, sq_nonneg (y - 3 / 5)]
      have hq : -(5 / 34 : ℝ) ≤ (34 / 5 : ℝ) * y ^ 4 - 2 * y ^ 2 := by
        nlinarith only [sq_nonneg (y ^ 2 - 5 / 34)]
      nlinarith only [hs, hq]
    · have hs : 9 / 25 ≤ y ^ 2 := by nlinarith only [hy, hyS, sq_nonneg (y - 3 / 5)]
      have hq : 0 ≤ ((34 / 5 : ℝ) * y ^ 2 - 2) * y ^ 2 :=
        mul_nonneg (by nlinarith only [hs]) (sq_nonneg y)
      nlinarith only [hq, sq_nonneg (1 - y)]
  have hnum : (1 + y) ^ 2 ≤
      (17 / 8 : ℝ) * (1 + p * y ^ (p - 1) + (p - 1) * y ^ p) := by
    nlinarith only [hpoly, hpy, hN]
  have he := small_negative_reverse hp hy
  have hd : 0 < (1 + y) ^ 2 := sq_pos_of_pos (by linarith)
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [he, hnum]

private theorem small_negative_unit_ratio {p y c : ℝ} (hp : 2 < p)
    (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hrev : 1 ≤ c * p * powerRemainder p 1 (-y)) :
    (powerRemainder p (-y) 1) ^ 2 ≤
      (c * (p - 1) ^ 2 / p) * powerRemainder p 1 (-y) := by
  have hp0 : 0 < p := by linarith
  have hf := small_negative_forward_le hp hy hy1
  have hf0 := powerRemainder_nonneg (show 1 ≤ p by linarith) (-y) 1
  have ha : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hsq : (powerRemainder p (-y) 1) ^ 2 ≤ ((p - 1) / p) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg ha hf0)]
  have hm := mul_le_mul_of_nonneg_left hrev (sq_nonneg ((p - 1) / p))
  have he : ((p - 1) / p) ^ 2 * (c * p * powerRemainder p 1 (-y)) =
      (c * (p - 1) ^ 2 / p) * powerRemainder p 1 (-y) := by
    field_simp [hp0.ne'] <;> ring
  calc
    _ ≤ ((p - 1) / p) ^ 2 := hsq
    _ ≤ ((p - 1) / p) ^ 2 * (c * p * powerRemainder p 1 (-y)) := by
      simpa only [mul_one] using hm
    _ = _ := he

-- Private signed unit and scaling estimates; not the final public bound.
private theorem small_rpow_tangent {a m z : ℝ} (ha : 1 ≤ a) (hm : 0 < m) (hz : 0 ≤ z) :
    m ^ a + a * m ^ (a - 1) * (z - m) ≤ z ^ a := by
  have hzm : 0 ≤ z / m := div_nonneg hz hm.le
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ z / m - 1 by linarith) ha
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le a)
  rw [show 1 + (z / m - 1) = z / m by ring] at hh
  have he : m ^ a * (z / m) ^ a = z ^ a := by
    rw [← Real.mul_rpow hm.le hzm]
    congr 1
    field_simp [hm.ne']
  calc
    _ = m ^ a * (1 + a * (z / m - 1)) := by
      rw [Real.rpow_sub hm a 1, Real.rpow_one]
      field_simp [hm.ne'] <;> ring
    _ ≤ m ^ a * (z / m) ^ a := hh
    _ = _ := he

private theorem small_rpow_concave_tangent {a m z : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 < m) (hz : 0 ≤ z) :
    z ^ a ≤ m ^ a + a * m ^ (a - 1) * (z - m) := by
  have hzm : 0 ≤ z / m := div_nonneg hz hm.le
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ z / m - 1 by linarith) ha0 ha1
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le a)
  rw [show 1 + (z / m - 1) = z / m by ring] at hh
  have he : m ^ a * (z / m) ^ a = z ^ a := by
    rw [← Real.mul_rpow hm.le hzm]
    congr 1
    field_simp [hm.ne']
  calc
    _ = m ^ a * (z / m) ^ a := he.symm
    _ ≤ m ^ a * (1 + a * (z / m - 1)) := hh
    _ = _ := by
      rw [Real.rpow_sub hm a 1, Real.rpow_one]
      field_simp [hm.ne'] <;> ring

private theorem small_positive_forward {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 - y) ^ 2 * powerRemainder p y 1 = y ^ p + (p - 1) - p * y := by
  have h := abs_rpow_eq_linear_add_powerRemainder hp y 1
  simp only [abs_of_nonneg hy, abs_one, Real.one_rpow, one_mul] at h
  nlinarith only [h]

private theorem small_positive_reverse {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 - y) ^ 2 * powerRemainder p 1 y =
      1 - p * y ^ (p - 1) + (p - 1) * y ^ p := by
  have hy1 : y ^ (p - 2) * y = y ^ (p - 1) := by
    convert! small_rpow_mul_one hy (show 0 < p - 2 by linarith) using 1 <;> congr 1 <;> ring
  have hy2 : y ^ (p - 1) * y = y ^ p := by
    convert! small_rpow_mul_one hy (show 0 < p - 1 by linarith) using 1 <;> congr 1 <;> ring
  have h := abs_rpow_eq_linear_add_powerRemainder hp 1 y
  simp only [abs_one, abs_of_nonneg hy, Real.one_rpow] at h
  have he : p * (y ^ (p - 2) * y) * (1 - y) =
      p * y ^ (p - 1) - p * y ^ p := by
    rw [hy1, ← hy2]
    ring
  rw [he] at h
  nlinarith only [h]

private theorem small_positive_unit_reverse_comparison {p y : ℝ}
    (hp : 2 < p) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    powerRemainder p y 1 ≤ (p - 1) * powerRemainder p 1 y := by
  by_cases hyE : y = 1
  · subst y
    rw [powerRemainder_self]
    simp only [abs_one, Real.one_rpow, mul_one]
    nlinarith only [mul_nonneg (show 0 ≤ p - 2 by linarith) (show 0 ≤ p - 1 by linarith)]
  have hlt : y < 1 := lt_of_le_of_ne hy1 hyE
  have hp0 : 0 < p := by linarith
  have ht : y ^ (p - 1) + (p - 1) * y ^ (p - 2) * (1 - y) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp only [hy0, Real.zero_rpow (show p - 1 ≠ 0 by linarith),
        Real.zero_rpow (show p - 2 ≠ 0 by linarith), mul_zero, zero_mul, zero_add]
      norm_num
    · have ht := small_rpow_tangent (show 1 ≤ p - 1 by linarith)
        (lt_of_le_of_ne hy (Ne.symm hy0)) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [Real.one_rpow, show p - 1 - 1 = p - 2 by ring] using ht
  have hyP1 : y ^ (p - 2) * y = y ^ (p - 1) := by
    convert! small_rpow_mul_one hy (show 0 < p - 2 by linarith) using 1 <;> congr 1 <;> ring
  have hyP2 : y ^ (p - 1) * y = y ^ p := by
    convert! small_rpow_mul_one hy (show 0 < p - 1 by linarith) using 1 <;> congr 1 <;> ring
  have he : p * (1 - y) ^ 2 *
      ((p - 1) * powerRemainder p 1 y - powerRemainder p y 1) =
      p * y * (1 - (y ^ (p - 1) + (p - 1) * y ^ (p - 2) * (1 - y))) := by
    calc
      _ = (p - 1) * (p * (1 - y) ^ 2 * powerRemainder p 1 y) -
          p * (1 - y) ^ 2 * powerRemainder p y 1 := by ring
      _ = _ := by
        rw [small_positive_forward hp hy, small_positive_reverse hp hy, ← hyP2, ← hyP1]
        ring
  have hn : 0 ≤ p * (1 - y) ^ 2 *
      ((p - 1) * powerRemainder p 1 y - powerRemainder p y 1) := by
    rw [he]
    exact mul_nonneg (mul_nonneg hp0.le hy) (sub_nonneg.mpr ht)
  have hd : 0 < p * (1 - y) ^ 2 := mul_pos hp0 (sq_pos_of_pos (by linarith))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hd)

private theorem small_positive_unit_ratio {p y c : ℝ} (hp : 2 < p)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : p / 2 ≤ c) :
    (powerRemainder p y 1) ^ 2 ≤
      (c * (p - 1) ^ 2 / p) * powerRemainder p 1 y := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ p - 1 := by linarith
  have hf0 := powerRemainder_nonneg (show 1 ≤ p by linarith) y 1
  have hr0 := powerRemainder_nonneg (show 1 ≤ p by linarith) 1 y
  have h1 := small_positive_unit_reverse_comparison hp hy hy1
  have h2 := small_remainder_mono hp hy hy1 (by norm_num : (0 : ℝ) ≤ 1)
  rw [powerRemainder_self] at h2
  simp only [abs_one, Real.one_rpow, mul_one] at h2
  have hsq : (powerRemainder p y 1) ^ 2 ≤
      ((p - 1) / 2) * ((p - 1) * powerRemainder p 1 y) := by
    calc
      _ ≤ ((p - 1) / 2) * powerRemainder p y 1 :=
        by simpa only [pow_two] using mul_le_mul_of_nonneg_right h2 hf0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hcoef : (p - 1) ^ 2 / 2 ≤ c * (p - 1) ^ 2 / p := by
    apply (le_div_iff₀ hp0).mpr
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (p - 1))
    nlinarith only [hh]
  calc
    _ ≤ ((p - 1) / 2) * ((p - 1) * powerRemainder p 1 y) := hsq
    _ = ((p - 1) ^ 2 / 2) * powerRemainder p 1 y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hr0

private theorem small_inner_unit_ratio {p u : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4)
    (hu : |u| ≤ 1) :
    (powerRemainder p u 1) ^ 2 ≤
      ((if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * (p - 1) ^ 2 / p) *
        powerRemainder p 1 u := by
  by_cases hu0 : 0 ≤ u
  · apply small_positive_unit_ratio hp hu0 (le_trans (le_abs_self u) hu)
    split_ifs with hpL <;> linarith
  · have hy : 0 ≤ -u := by linarith
    have hy1 : -u ≤ 1 := by linarith [neg_le_abs u]
    have hr : 1 ≤ (if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * p *
        powerRemainder p 1 (-(-u)) := by
      split_ifs with hpL
      · exact small_negative_reverse_low hp hpL hy hy1
      · exact small_negative_reverse_high hp (by linarith) hpU hy hy1
    simpa only [neg_neg] using small_negative_unit_ratio hp hy hy1 hr

private theorem small_inner_ratio {p r x : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4)
    (hr : 0 ≤ r) (hx : |x| ≤ r) :
    (powerRemainder p x r) ^ 2 ≤
      ((if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * (p - 1) ^ 2 * r ^ (p - 2) / p) *
        powerRemainder p r x := by
  by_cases hr0 : r = 0
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by simpa only [hr0] using hx) (abs_nonneg x))
    subst r
    subst x
    simp only [powerRemainder_self, abs_zero, Real.zero_rpow (show p - 2 ≠ 0 by linarith),
      mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
    exact le_refl _
  have hrP : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let u : ℝ := x / r
  have hu : |u| ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_nonneg hr]
    exact (div_le_one hrP).mpr hx
  have hru : r * u = x := by dsimp [u]; field_simp [hr0]
  have hf : powerRemainder p x r = r ^ (p - 2) * powerRemainder p u 1 := by
    simpa only [hru, mul_one] using small_remainder_scale hp hr u 1
  have hb : powerRemainder p r x = r ^ (p - 2) * powerRemainder p 1 u := by
    simpa only [hru, mul_one] using small_remainder_scale hp hr 1 u
  have hunit := small_inner_unit_ratio hp hpU hu
  rw [hf, hb]
  calc
    _ = (r ^ (p - 2)) ^ 2 * (powerRemainder p u 1) ^ 2 := by ring
    _ ≤ (r ^ (p - 2)) ^ 2 *
        (((if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * (p - 1) ^ 2 / p) *
          powerRemainder p 1 u) := mul_le_mul_of_nonneg_left hunit (sq_nonneg _)
    _ = _ := by ring

-- Construction for the exterior and envelope steps of the original public bound.
private theorem small_weighted_affine_integral (r q A B : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (A + B * (r + t * (q - r)))) =
      A / 2 + B * (2 * r + q) / 6 := by
  have he : (fun t : ℝ => (1 - t) * (A + B * (r + t * (q - r)))) =
      (fun t => (A + B * r) + (-A + B * q - 2 * B * r) * t + (B * r - B * q) * t ^ 2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add
    (f := fun t : ℝ => (A + B * r) + (-A + B * q - 2 * B * r) * t)
    (g := fun t : ℝ => (B * r - B * q) * t ^ 2)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add
      (f := fun _ : ℝ => A + B * r)
      (g := fun t : ℝ => (-A + B * q - 2 * B * r) * t)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    _root_.integral_id, _root_.integral_pow]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0)]
  norm_num
  <;> ring

private theorem small_remainder_abs_le {p r q x : ℝ} (hp : 2 < p)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hx : |x| ≤ q) :
    powerRemainder p x r ≤ powerRemainder p q r := by
  have hi (z : ℝ) : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |r + t * (z - r)| ^ (p - 2)) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi x) (hi q)
  intro t ht
  have hc : 0 ≤ r + t * (q - r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hq]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  rw [abs_of_nonneg hc]
  calc
    |r + t * (x - r)| = |(1 - t) * r + t * x| := by congr 1; ring
    _ ≤ |(1 - t) * r| + |t * x| := abs_add_le _ _
    _ = (1 - t) * r + t * |x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2),
        abs_of_nonneg hr, abs_of_nonneg ht.1]
    _ ≤ r + t * (q - r) := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hx)]

private theorem small_remainder_jensen {p r q : ℝ} (hp : 2 < p) (hp3 : p ≤ 3)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    powerRemainder p q r ≤ (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2) := by
  let m : ℝ := (2 * r + q) / 3
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  by_cases hmZ : m = 0
  · have hrZ : r = 0 := by dsimp [m] at hmZ; linarith
    have hqZ : q = 0 := by dsimp [m] at hmZ; linarith
    subst r
    subst q
    simp only [powerRemainder_self, abs_zero, zero_mul, add_zero, zero_div,
      Real.zero_rpow (show p - 2 ≠ 0 by linarith), mul_zero, le_refl]
  have hm : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmZ)
  let A : ℝ := m ^ (p - 2) - (p - 2) * m ^ (p - 2 - 1) * m
  let B : ℝ := (p - 2) * m ^ (p - 2 - 1)
  have hi : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |r + t * (q - r)| ^ (p - 2)) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  have hj : IntervalIntegrable
      (fun t : ℝ => (1 - t) * (A + B * (r + t * (q - r)))) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul
      (continuous_const.add (continuous_const.mul
        (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi hj
    (fun t ht => by
      have hz : 0 ≤ r + t * (q - r) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hq]
      have htangent := small_rpow_concave_tangent (show 0 ≤ p - 2 by linarith)
        (show p - 2 ≤ 1 by linarith) hm hz
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
      rw [abs_of_nonneg hz]
      convert! htangent using 1 <;> dsimp [A, B] <;> ring)
  rw [small_weighted_affine_integral] at hh
  unfold powerRemainder
  have hmean : 2 * r + q = 3 * m := by dsimp [m]; ring
  have he : A / 2 + B * (2 * r + q) / 6 = m ^ (p - 2) / 2 := by
    rw [hmean]
    dsimp [A, B]
    ring
  rw [he] at hh
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ p - 1 by linarith)
  change (p - 1) * _ ≤ (p - 1) / 2 * m ^ (p - 2)
  nlinarith only [hf]

private theorem small_remainder_chord {p r q : ℝ} (hp : 3 ≤ p)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    powerRemainder p q r ≤ (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)) := by
  let A : ℝ := r ^ (p - 2)
  let B : ℝ := q ^ (p - 2) - r ^ (p - 2)
  have hi : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |r + t * (q - r)| ^ (p - 2)) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  have hj : IntervalIntegrable
      (fun t : ℝ => (1 - t) * (A + B * t)) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi hj
    (fun t ht => by
      have hz : 0 ≤ r + t * (q - r) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hq]
      have hc := (convexOn_rpow (show 1 ≤ p - 2 by linarith)).2 hr hq
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
      rw [abs_of_nonneg hz]
      change ((1 - t) * r + t * q) ^ (p - 2) ≤
        (1 - t) * r ^ (p - 2) + t * q ^ (p - 2) at hc
      rw [show (1 - t) * r + t * q = r + t * (q - r) by ring] at hc
      convert! hc using 1 <;> dsimp [A, B] <;> ring)
  have he : (∫ t in (0 : ℝ)..1, (1 - t) * (A + B * t)) = A / 2 + B / 6 := by
    simpa only [zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_add] using
      small_weighted_affine_integral 0 1 A B
  rw [he] at hh
  unfold powerRemainder
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ p - 1 by linarith)
  dsimp [A, B] at hf
  nlinarith only [hf]

private theorem small_remainder_exterior {p r x : ℝ} (hp : 2 < p)
    (hr : 0 ≤ r) (hx : r ≤ |x|) :
    powerRemainder p x r ≤ powerRemainder p r x := by
  let f : ℝ → ℝ := fun t => (1 - 2 * t) * |r + t * (x - r)| ^ (p - 2)
  have hf : Continuous f :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
  have hflip : (∫ t in (1 / 2 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..(1 / 2), f (1 - t) := by
    symm
    convert! intervalIntegral.integral_comp_sub_left f (a := (0 : ℝ)) (b := 1 / 2) 1 using 1 <;> norm_num
  have hpair : (∫ t in (0 : ℝ)..1, f t) =
      ∫ t in (0 : ℝ)..(1 / 2), f t + f (1 - t) := by
    rw [intervalIntegral.integral_add (f := f) (g := fun t : ℝ => f (1 - t))
      (hf.intervalIntegrable _ _)
      ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _), ← hflip,
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
  have hx2 : r ^ 2 ≤ x ^ 2 := by
    have hh := (sq_le_sq₀ hr (abs_nonneg x)).mpr hx
    simpa only [sq_abs] using hh
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : f t + f (1 - t) ≤ 0 := by
    have hsq : (r + t * (x - r)) ^ 2 ≤ (r + (1 - t) * (x - r)) ^ 2 := by
      have h := mul_nonneg (show 0 ≤ 1 - 2 * t by linarith [ht.2]) (sub_nonneg.mpr hx2)
      nlinarith only [h]
    have habs : |r + t * (x - r)| ≤ |r + (1 - t) * (x - r)| := by
      apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      simpa only [sq_abs] using hsq
    have hh := Real.rpow_le_rpow (abs_nonneg _) habs (show 0 ≤ p - 2 by linarith)
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - 2 * t by linarith [ht.2])
      (sub_nonpos.mpr hh)
    dsimp [f]
    nlinarith only [hmul]
  have hi : (∫ t in (0 : ℝ)..(1 / 2), f t + f (1 - t)) ≤ 0 := by
    have hneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun t ht => neg_nonneg.mpr (hpoint t ht))
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  have hs : skewPowerRemainder p 1 x r ≤ 0 := by
    rw [skewPowerRemainder_integral hp, show 1 + (1 : ℝ) = 2 by norm_num]
    change (p - 1) * (∫ t in (0 : ℝ)..1, f t) ≤ 0
    rw [hpair]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hi
  unfold skewPowerRemainder at hs
  linarith

/-- Original signed small-pair ratio, including all zero/diagonal cases and closed joins. -/
theorem powerRemainder_small_pair_ratio {p r q x : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hx : |x| ≤ q) :
    (powerRemainder p x r) ^ 2 ≤
      ((if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
        max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
          (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
           else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))) *
        powerRemainder p r x := by
  let rho : ℝ := if p ≤ 17 / 5 then 1 else 17 / 14
  let A : ℝ := (7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p
  let J : ℝ := if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
    else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2))
  have hf0 := powerRemainder_nonneg (show 1 ≤ p by linarith) x r
  have hb0 := powerRemainder_nonneg (show 1 ≤ p by linarith) r x
  have hrho : 1 ≤ rho := by dsimp [rho]; split_ifs <;> norm_num
  have hJ : powerRemainder p x r ≤ J := by
    apply le_trans (small_remainder_abs_le hp hr hq hx)
    dsimp [J]
    split_ifs with hp3
    · exact small_remainder_jensen hp hp3 hr hq
    · exact small_remainder_chord (by linarith) hr hq
  have hJ0 : 0 ≤ J := hf0.trans hJ
  have hmax0 : 0 ≤ max A J := hJ0.trans (le_max_right _ _)
  have hmax : max A J ≤ rho * max A J := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrho) hmax0]
  change (powerRemainder p x r) ^ 2 ≤ (rho * max A J) * powerRemainder p r x
  by_cases hinner : |x| ≤ r
  · have hi := small_inner_ratio hp hpU hr hinner
    have he : (if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) *
        (p - 1) ^ 2 * r ^ (p - 2) / p = rho * A := by
      dsimp [rho, A]
      split_ifs <;> ring
    rw [he] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left A J) (by linarith)) hb0)
  · have ho := small_remainder_exterior hp hr (le_of_not_ge hinner)
    calc
      _ = powerRemainder p x r * powerRemainder p x r := by ring
      _ ≤ J * powerRemainder p x r := mul_le_mul_of_nonneg_right hJ hf0
      _ ≤ J * powerRemainder p r x := mul_le_mul_of_nonneg_left ho hJ0
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right A J).trans hmax) hb0

end HlawkaSchatten.AboveExponent
