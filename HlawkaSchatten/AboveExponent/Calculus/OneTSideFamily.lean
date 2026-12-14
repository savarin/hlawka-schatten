/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTSideCubic

/-!
# The original side comparison holds over the whole parameter rectangle

The original coefficient guards pay every nonnegative d and t in[0,1],
including t=1 and the nonpositive affine-expression branch.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original side family is strict throughout its full closed parameter domain. -/
theorem oneT_side_family_bound {a b c D A B d t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hcb : c < b)
    (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMcube : 64 * A ^ 3 ≤ 243 * (D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)))
    (hNsquare : B ^ 2 ≤ D * b / a ^ 2) (hcoeff : 1 < A + B + D / (2 * a))
    (hd : 0 ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * d ^ 2 * (a - (b - c * t) * d) * (1 - t ^ 2) < D * (1 + d) ^ 2 := by
  let E := a - (b - c * t) * d
  have hfac : 0 ≤ 1 - t ^ 2 := by
    have hh := (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
    nlinarith only [hh]
  have hden : 0 < D * (1 + d) ^ 2 := mul_pos hD (sq_pos_of_pos (by linarith only [hd]))
  change 2 * d ^ 2 * E * (1 - t ^ 2) < D * (1 + d) ^ 2
  by_cases hE : 0 < E
  · have hbct : 0 < b - c * t := by
      have hh := mul_le_mul_of_nonneg_left ht.2 hc
      nlinarith only [hh, hcb]
    let R := (b - c * t) * d / a
    have hR : 0 ≤ R := div_nonneg (mul_nonneg hbct.le hd) ha.le
    have hK : 0 < b + a * R - c * t := by
      have hh := mul_nonneg ha.le hR
      linarith only [hbct, hh]
    have hbar := oneT_side_cubic_bound ha hc hcb hD hA hB hMcube hNsquare hcoeff hR
    have htarget : 2 * a ^ 3 * R ^ 2 * (1 - R) * (1 - t ^ 2) <
        D * (b + a * R - c * t) ^ 2 := by
      rcases eq_or_lt_of_le ht.2 with he | he
      · subst t
        simpa only [one_pow, sub_self, mul_zero] using mul_pos hD (sq_pos_of_pos hK)
      · have hfac' : 0 < 1 - t ^ 2 := by
          have hh := (sq_lt_sq₀ ht.1 zero_le_one).mpr he
          nlinarith only [hh]
        have hm := mul_lt_mul_of_pos_right hbar hfac'
        have hid : D * (b + a * R - c * t) ^ 2 -
            D * ((b + a * R) ^ 2 - c ^ 2) * (1 - t ^ 2) = D * ((b + a * R) * t - c) ^ 2 := by
          ring
        have hh := mul_nonneg hD.le (sq_nonneg ((b + a * R) * t - c))
        nlinarith only [hm, hid, hh]
    have hid : (D * (1 + d) ^ 2 - 2 * d ^ 2 * E * (1 - t ^ 2)) * (b - c * t) ^ 2 =
        D * (b + a * R - c * t) ^ 2 - 2 * a ^ 3 * R ^ 2 * (1 - R) * (1 - t ^ 2) := by
      dsimp only [E, R]
      field_simp [ha.ne']
      <;> ring
    have hpos : 0 < (D * (1 + d) ^ 2 - 2 * d ^ 2 * E * (1 - t ^ 2)) * (b - c * t) ^ 2 := by
      rw [hid]
      exact sub_pos.mpr htarget
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) (sq_nonneg (b - c * t))
    exact (not_lt_of_ge hh) hpos
  · have hnonpos := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * d ^ 2) (le_of_not_gt hE)
    exact (mul_nonpos_of_nonpos_of_nonneg hnonpos hfac).trans_lt hden

end HlawkaSchatten.AboveExponent
