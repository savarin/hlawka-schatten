/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.M0FixedAnchors
/-! # Original Q3 length chords on their full positive parameter intervals -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem upperRayM0_sum_chord {S : ℝ} (hS0 : (83/50:ℝ) ≤ S) (hS1 : S ≤ 3) :
    (57/100:ℝ)+(69/100:ℝ)*(S-(83/50:ℝ)) ≤ upperRayM0 (S-1) 2 := by
  let v := (S-(83/50:ℝ))/(67/50:ℝ)
  let u := 1-v
  have hu : 0 ≤ u := by dsimp only [u,v];linarith only [hS1]
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hS0) (by norm_num)
  have huv : u+v=1 := by dsimp only [u];ring
  have hy : u*(33/50:ℝ)+v*2=S-1 := by dsimp only [u,v];ring
  have hz : u*2+v*2=2 := by nlinarith only [huv]
  have hc := upperRayM0_concave_mix (by norm_num : (0:ℝ)<33/50)
    (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2) hu hv huv
  rw [hy,hz] at hc
  calc
    _ = u*(57/100:ℝ)+v*(7473/5000:ℝ) := by dsimp only [u,v];ring
    _ ≤ u*upperRayM0 (33/50:ℝ) 2+v*upperRayM0 2 2 := add_le_add
      (mul_le_mul_of_nonneg_left (by simpa only [div_one] using upperRayM0_anchor_small_sum) hu)
      (mul_le_mul_of_nonneg_left (by simpa only [div_one] using upperRayM0_anchor_large_sum) hv)
    _ ≤ _ := hc

theorem upperRayM0_relative_floor {n : ℝ} (hn0 : 0 < n) (hn1 : n ≤ 1) :
    (24/25:ℝ)*n ≤ upperRayM0 (n+(21/100:ℝ)) (3/2:ℝ) := by
  have hy0 : 0 < n*(121/100:ℝ) := mul_pos hn0 (by norm_num)
  have hz0 : 0 < n*(3/2:ℝ) := mul_pos hn0 (by norm_num)
  have hmono1 := upperRayM0_mono_first hy0
    (show n*(121/100:ℝ)≤n+(21/100:ℝ) by linarith only [hn1]) hz0
  have hmono2 := upperRayM0_mono_second
    (by linarith only [hn0] : (0:ℝ)<n+(21/100:ℝ)) hz0
    (show n*(3/2:ℝ)≤(3/2:ℝ) by linarith only [hn1])
  have hhom := upperRayM0_positive_homogeneous hn0
    (by norm_num : (0:ℝ)<121/100) (by norm_num : (0:ℝ)<3/2)
  have h := mul_le_mul_of_nonneg_left upperRayM0_anchor_relative hn0.le
  rw [←hhom] at h
  have h0 : (24/25:ℝ)*n ≤ upperRayM0 (n*(121/100:ℝ)) (n*(3/2:ℝ)) := by
    simpa only [mul_comm] using h
  exact h0.trans (hmono1.trans hmono2)

theorem upperRayM0_relative_chord {n : ℝ} (hn0 : (47/100:ℝ) ≤ n) (hn1 : n ≤ 1) :
    (57/100:ℝ)+(39/53:ℝ)*(n-(47/100:ℝ)) ≤ upperRayM0 (n+(21/100:ℝ)) (3/2:ℝ) := by
  let v := (n-(47/100:ℝ))/(53/100:ℝ)
  let u := 1-v
  have hu : 0 ≤ u := by dsimp only [u,v];linarith only [hn1]
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hn0) (by norm_num)
  have huv : u+v=1 := by dsimp only [u];ring
  have hy : u*(17/25:ℝ)+v*(121/100:ℝ)=n+(21/100:ℝ) := by dsimp only [u,v];ring
  have hz : u*(3/2:ℝ)+v*(3/2:ℝ)=(3/2:ℝ) := by nlinarith only [huv]
  have hc := upperRayM0_concave_mix (by norm_num : (0:ℝ)<17/25)
    (by norm_num : (0:ℝ)<3/2) (by norm_num : (0:ℝ)<121/100)
    (by norm_num : (0:ℝ)<3/2) hu hv huv
  rw [hy,hz] at hc
  calc
    _ = u*(57/100:ℝ)+v*(24/25:ℝ) := by dsimp only [u,v];ring
    _ ≤ u*upperRayM0 (17/25:ℝ) (3/2:ℝ)+v*upperRayM0 (121/100:ℝ) (3/2:ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left upperRayM0_anchor_chord hu)
      (mul_le_mul_of_nonneg_left upperRayM0_anchor_relative hv)
    _ ≤ _ := hc

end HlawkaSchatten.AboveExponent.UpperRay
