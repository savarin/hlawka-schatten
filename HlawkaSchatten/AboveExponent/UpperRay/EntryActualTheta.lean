/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualThetaBalances
public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaJoinV2
/-! # Original Q5 actual theta bound on the SAME compatible physical frame -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The intermediate frame fields are exactly those constructed by the paid actual Q4 theorem. -/
theorem entry_actual_theta_of_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hhead : ∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit m m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| < (69 / 100 : ℝ)) (m : Fin 3) :
    -X.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal X.inputs m := by
  by_contra hn
  have hcounter : (119 / 100 : ℝ) * stationarityTotal X.inputs m < -X.inputUnit m m := lt_of_not_ge hn
  obtain ⟨i, k, him, hkm, hik, hneg, horder⟩ := entry_actual_theta_negative_pair hp X m (hw m) hcounter
  have hheadpos : 0 < X.pairUnit m m :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).trans_le (hhead m)
  have hU := (separation_actual_off_input hp X hw hhead hoff k m hkm).2
  have hu : 0 < X.inputUnit k m := by linarith only [hU]
  have hd := entry_actual_theta_selected_balances hp X m i k him hkm hik
    (hw m) hheadpos hu hneg horder hcounter
  have hpar := sharp_upper_ray_reciprocal hp
  have hell : sharpReciprocal p ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
  have hz1 : -X.pairUnit i m ≤ (69 / 100 : ℝ) := by
    have h := (hoff i m him).le
    simpa only [abs_of_neg hneg] using h
  have hC := separation_actual_head_power hp X m hheadpos
    (fun j hj => (hoff m j (Ne.symm hj)).le)
  exact entry_theta_counterfactual_exclusion (by linarith only [hp]) hpar.1.le hell
    ⟨X.input_pos m, X.input_le_one m⟩ (actual_upper_ray_input_gt_021 hp X k).le
    (separation_pair_length_ge057 hp X i)
    (actual_upper_ray_pair_relative_floor10 hp X i m (Ne.symm him))
    (entry_actual_theta_pair_reserve hp X m i k him hkm hik)
    ⟨by linarith only [hneg], hz1⟩ (hw m).le hd.2.2.2 hcounter.le hd.1
    hu.le hC.le hd.2.1 hd.2.2.1.le

/-- No frame, row, scalar-budget or entry oracle remains in this actual existential consumer. -/
theorem entry_exists_theta_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧ (∀ m, Y.HasColumnLabel m m) ∧
      (∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ Y.pairUnit m m) ∧
      (∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ)) ∧
      (∀ m, (133 / 200 : ℝ) < (Y.pairUnit m m) ^ (p - 1)) ∧
      (∀ i m, i ≠ m → (29 / 100 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m) ∧
      (∀ i m, i ≠ m → (29 / 100 : ℝ) < Y.inputUnit i m) ∧
      ∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m := by
  obtain ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hh, hoff, hc, huH, hu⟩ :=
    separation_exists_physical_frame hp X
  have htheta (m : Fin 3) := entry_actual_theta_of_frame hp Y hw hh hoff m
  exact ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hh, hoff, hc, huH, hu, htheta⟩

end HlawkaSchatten.AboveExponent.UpperRay
