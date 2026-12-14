/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTCoupledDeficits

/-!
# Original positive-column angular geometry

The same angular equality yields both the linear and quadratic signs.
No extra shape restriction or omission of a closed endpoint is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem pair_concave_lower {q a b u v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hv : 0 ≤ v) (hsum : a + b = u + v) (ha : a ≤ u) (hb : b ≤ u) :
    u ^ q + v ^ q ≤ a ^ q + b ^ q := by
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
    have hca := (Real.concaveOn_rpow hq0 hq1).2 hv (hv.trans hvu)
      he' ht (by linarith only [hsumt] : eta + theta = 1)
    have hcb := (Real.concaveOn_rpow hq0 hq1).2 hv (hv.trans hvu) ht he' hsumt
    simp only [smul_eq_mul, heqA, heqB] at hca hcb
    have hid : eta * v ^ q + theta * u ^ q + (theta * v ^ q + eta * u ^ q) =
        u ^ q + v ^ q := by
      calc
        _ = (theta + eta) * (u ^ q + v ^ q) := by ring
        _ = _ := by rw [hsumt, one_mul]
    exact hid ▸ add_le_add hca hcb

/-- Every lower nonnegative angular power retains the original less-spread-pair inequality. -/
theorem oneT_angular_lower_power {s t x g z : ℝ} (hs : 0 < s)
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hz : 0 ≤ z)
    (hangular : x ^ s + g ^ s = 1 + z ^ s) :
    1 + z ^ t ≤ x ^ t + g ^ t := by
  have hxp : x ^ s ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hs.le
  have hgp : g ^ s ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hg.1 hg.2 hs.le
  have hp := pair_concave_lower (div_nonneg ht0 hs.le) ((div_le_one hs).mpr hts)
    (Real.rpow_nonneg hz s) hangular hxp hgp
  rw [Real.one_rpow, ← Real.rpow_mul hz, ← Real.rpow_mul hx.1, ← Real.rpow_mul hg.1] at hp
  have he : s * (t / s) = t := by field_simp [hs.ne']
  simpa only [he] using hp

/-- The exact signs and identities used when the two original costs are added. -/
theorem oneT_angular_geometry {s x g z : ℝ} (hs : 2 ≤ s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzg : z ≤ g)
    (hangular : x ^ s + g ^ s = 1 + z ^ s) :
    0 ≤ x + g - 1 - z ∧ 0 ≤ x ^ 2 + g ^ 2 - 1 - z ^ 2 ∧ |x - g| ≤ 1 - z ∧
    (x - z) * (1 - x) + (g - z) * (1 - g) =
      (1 + z) * (x + g - 1 - z) - (x ^ 2 + g ^ 2 - 1 - z ^ 2) ∧
    |(x - z) * (1 - x) - (g - z) * (1 - g)| = |x - g| * (x + g - 1 - z) ∧
    2 * (1 + z) * (x + g - 1 - z) = (1 - z) ^ 2 - |x - g| ^ 2 +
      2 * (x ^ 2 + g ^ 2 - 1 - z ^ 2) - (x + g - 1 - z) ^ 2 := by
  have hs0 : 0 < s := by linarith only [hs]
  have hlin := oneT_angular_lower_power hs0 (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith only [hs] : 1 ≤ s) hx hg hz hangular
  simp only [Real.rpow_one] at hlin
  have hu : 0 ≤ x + g - 1 - z := by linarith only [hlin]
  have hsq := oneT_angular_lower_power hs0 (by norm_num : (0 : ℝ) ≤ 2) hs hx hg hz hangular
  simp only [Real.rpow_two] at hsq
  have hO : 0 ≤ x ^ 2 + g ^ 2 - 1 - z ^ 2 := by linarith only [hsq]
  refine ⟨hu, hO, abs_le.mpr ⟨by linarith only [hx.1, hx.2, hg.1, hg.2, hzx],
    by linarith only [hx.2, hzg]⟩, ?_, ?_, ?_⟩
  · ring
  · rw [show (x - z) * (1 - x) - (g - z) * (1 - g) =
        (g - x) * (x + g - 1 - z) by ring,
      abs_mul, abs_sub_comm g x, abs_of_nonneg hu]
  · rw [sq_abs]
    ring

end HlawkaSchatten.AboveExponent
