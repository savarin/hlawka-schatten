/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTAngularGeometry

/-!
# The original remaining-column lower powers

The exact two row powers determine a concavity comparison. The negative
column's midpoint bound retains the same two own pair representations.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The actual row deficit pays both individual roots and the original joint lower power. -/
theorem corner_row_lower_power {p s Y L W : ℝ} (hp : 0 < p) (hs : 0 < s) (hsp : s ≤ p)
    (hY : Y ∈ Set.Icc (0 : ℝ) 1) (hL : L ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ Set.Icc (0 : ℝ) 1) (hdef : 2 - Y ^ p - L ^ p ≤ W) :
    (1 - W) ^ (1 / p) ≤ Y ∧ (1 - W) ^ (1 / p) ≤ L ∧
      1 + (1 - W) ^ (s / p) ≤ Y ^ s + L ^ s := by
  have hYp : Y ^ p ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hY.1 hY.2 hp.le
  have hLp : L ^ p ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hL.1 hL.2 hp.le
  have hYW : 1 - W ≤ Y ^ p := by linarith only [hLp, hdef]
  have hLW : 1 - W ≤ L ^ p := by linarith only [hYp, hdef]
  have hroot (x : ℝ) (hx : 0 ≤ x) (hbound : 1 - W ≤ x ^ p) : (1 - W) ^ (1 / p) ≤ x := by
    have hh := Real.rpow_le_rpow (sub_nonneg.mpr hW.2) hbound (one_div_pos.mpr hp).le
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one] at hh
    exact hh
  refine ⟨hroot Y hY.1 hYW, hroot L hL.1 hLW, ?_⟩
  let B := Y ^ p + L ^ p - 1
  have hB : 0 ≤ B := by dsimp only [B]; linarith only [hdef, hW.2]
  let z := B ^ (1 / p)
  have hz : 0 ≤ z := Real.rpow_nonneg hB _
  have hzp : z ^ p = B := by
    dsimp only [z]
    rw [← Real.rpow_mul hB, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hangular : Y ^ p + L ^ p = 1 + z ^ p := by rw [hzp]; dsimp only [B]; ring
  have hsum := oneT_angular_lower_power hp hs.le hsp hY hL hz hangular
  have hbase : 1 - W ≤ B := by dsimp only [B]; linarith only [hdef]
  have hchange := Real.rpow_le_rpow (sub_nonneg.mpr hW.2) hbase (div_nonneg hs.le hp.le)
  have he : (1 / p) * s = s / p := by ring
  have hzs : z ^ s = B ^ (s / p) := by dsimp only [z]; rw [← Real.rpow_mul hB, he]
  rw [hzs] at hsum
  linarith only [hsum, hchange]

/-- The original midpoint convexity lower bound, with the own length coefficient at most one. -/
theorem corner_negative_angular_lower {s V t a k : ℝ} (hs : 1 ≤ s)
    (hV : 0 ≤ V) (ht : 0 ≤ t) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    k * (2 : ℝ) ^ (1 - s) * (V + a * t) ^ s ≤ k * V ^ s + t ^ s := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hc := (convexOn_rpow hs).2 hV ht
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : ((V + t) / 2) ^ s ≤ (V ^ s + t ^ s) / 2 := by
    convert! hc using 1 <;> congr 1 <;> ring
  have htwo : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.div_rpow (add_nonneg hV ht) (by norm_num)] at hmid
  have hmid' := (div_le_div_iff₀ htwo (by norm_num : (0 : ℝ) < 2)).mp hmid
  have hrepr : (2 : ℝ) ^ (1 - s) = 2 / (2 : ℝ) ^ s := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have hconv : (2 : ℝ) ^ (1 - s) * (V + t) ^ s ≤ V ^ s + t ^ s := by
    rw [hrepr]
    apply (mul_le_mul_iff_right₀ htwo).mp
    field_simp [htwo.ne']
    nlinarith only [hmid']
  have hsmall := mul_le_mul_of_nonneg_left hconv hk.1
  have hdrop := mul_le_mul_of_nonneg_right hk.2 (Real.rpow_nonneg ht s)
  have hvt : V + a * t ≤ V + t := by
    nlinarith only [mul_le_mul_of_nonneg_right ha.2 ht]
  have hpower : (V + a * t) ^ s ≤ (V + t) ^ s :=
    Real.rpow_le_rpow (add_nonneg hV (mul_nonneg ha.1 ht)) hvt hs0
  have hweighted := mul_le_mul_of_nonneg_left hpower
    (mul_nonneg hk.1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - s)).le)
  nlinarith only [hsmall, hdrop, hweighted]

end HlawkaSchatten.AboveExponent
