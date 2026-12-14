/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Joint power budget after retaining the mixed diagonal overlap

Two-point convexity retains the subtracted T diagonal in the same
joint power budget. Closed zero endpoints need no differentiability.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem pair_spread {q a b u v : ℝ} (hq : 1 ≤ q) (hv : 0 ≤ v)
    (hsum : a + b = u + v) (ha : a ≤ u) (hb : b ≤ u) :
    a ^ q + b ^ q ≤ u ^ q + v ^ q := by
  have hva : v ≤ a := by linarith only [hsum, hb]
  have hvu : v ≤ u := hva.trans ha
  rcases eq_or_lt_of_le hvu with he | he
  · subst v
    have hea : a = u := by linarith only [hsum, ha, hb]
    have heb : b = u := by linarith only [hsum, ha, hb]
    rw [hea, heb]
  · have hd : 0 < u - v := sub_pos.mpr he
    let theta := (a - v) / (u - v)
    let eta := (u - a) / (u - v)
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hva) hd.le
    have he' : 0 ≤ eta := div_nonneg (sub_nonneg.mpr ha) hd.le
    have hsumt : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqA : eta * v + theta * u = a := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqB : theta * v + eta * u = b := by
      have hb' : b = u + v - a := by linarith only [hsum]
      rw [hb']
      dsimp only [theta, eta]
      field_simp [hd.ne']
      ring
    have hca := (convexOn_rpow hq).2 hv (hv.trans hvu)
      he' ht (by linarith only [hsumt] : eta + theta = 1)
    have hcb := (convexOn_rpow hq).2 hv (hv.trans hvu) ht he' hsumt
    simp only [smul_eq_mul, heqA, heqB] at hca hcb
    have hid : eta * v ^ q + theta * u ^ q + (theta * v ^ q + eta * u ^ q) =
        u ^ q + v ^ q := by
      calc
        _ = (theta + eta) * (u ^ q + v ^ q) := by ring
        _ = _ := by rw [hsumt, one_mul]
    exact hid ▸ add_le_add hca hcb

/-- Retaining a common smaller coordinate yields the exact convex power overlap bound. -/
theorem rpow_overlap_le {q a b h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    (hha : h ≤ a) (hhb : h ≤ b) :
    a ^ q + b ^ q - h ^ q ≤ (a + b - h) ^ q := by
  have he := pair_spread (q := q) (a := a) (b := b) (u := a + b - h) (v := h)
    hq hh (by ring) (by linarith only [hhb]) (by linarith only [hha])
  linarith only [he]

/-- The original mixed s-power budget pays the SAME four p-powers with the diagonal subtracted. -/
theorem mixed_corner_joint_power {s X Z z h Q : ℝ} (hs : 0 < s)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h) (hQ : 0 ≤ Q)
    (hhZ : h ≤ Z) (hhz : h ≤ z)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s - h ^ s) :
    X ^ (s + 1) + Z ^ (s + 1) + z ^ (s + 1) - h ^ (s + 1) ≤ Q ^ (s + 1) := by
  let q := (s + 1) / s
  let T := Z ^ s + z ^ s - h ^ s
  have hq : 1 ≤ q := by dsimp only [q]; apply (le_div_iff₀ hs).mpr; linarith only
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpowZ := Real.rpow_le_rpow hh hhZ hs.le
  have hpowz := Real.rpow_le_rpow hh hhz hs.le
  have hT : 0 ≤ T := by dsimp only [T]; linarith only [hpowZ, Real.rpow_nonneg hz s]
  have hoverlap := rpow_overlap_le hq (Real.rpow_nonneg hh s) hpowZ hpowz
  have hadd := rpow_overlap_le (q := q) (a := X ^ s) (b := T) (h := 0) hq le_rfl
    (Real.rpow_nonneg hX s) hT
  rw [Real.zero_rpow hq0.ne', sub_zero, sub_zero] at hadd
  have hsum : (X ^ s) ^ q + (Z ^ s) ^ q + (z ^ s) ^ q - (h ^ s) ^ q ≤
      (X ^ s + T) ^ q := by
    change (Z ^ s) ^ q + (z ^ s) ^ q - (h ^ s) ^ q ≤ T ^ q at hoverlap
    linarith only [hoverlap, hadd]
  have htotal : X ^ s + T = Q ^ s := by dsimp only [T]; linarith only [hbudget]
  have he : s * q = s + 1 := by dsimp only [q]; field_simp [hs.ne']
  rw [htotal, ← Real.rpow_mul hX, ← Real.rpow_mul hZ, ← Real.rpow_mul hz,
    ← Real.rpow_mul hh, ← Real.rpow_mul hQ, he] at hsum
  exact hsum

end HlawkaSchatten.AboveExponent
