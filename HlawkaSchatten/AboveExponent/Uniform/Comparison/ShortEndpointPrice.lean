/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.EndpointCurvature

/-! A cleared endpoint-one payment derives the sign of the endpoint factor before multiplying. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem short_endpoint_coordinate_price {p w Y A u n G H J m : ℝ}
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hY : 59 / 100 ≤ Y) (hY1 : Y ≤ 1) (hu : 0 < u) (hA : 0 ≤ A)
    (hn : 0 < n) (hG : 0 ≤ G) (hH : 0 ≤ H) (hJ : 0 < J) (hm : 0 ≤ m)
    (hcoefficient : (G / J) * H ≤ A * u)
    (hpaid : m * ((1 + Y) / 2) * J * n <
      G * H * (((1 + Y) / 2) - (p - 3) * (1 - (1 + Y) / 2)) * shortEndpointFactor p w Y) :
    m / u ≤ (A / n) * skewPowerRemainder p w 1 Y := by
  let M : ℝ := (1 + Y) / 2
  let K : ℝ := M - (p - 3) * (1 - M)
  let B : ℝ := shortEndpointFactor p w Y
  let L : ℝ := (1 - (p - 3) * (1 - M) / M) * B
  have hM : 0 < M := by dsimp only [M]; linarith only [hY]
  have hlin := (shortChord_power_lower (show 0 ≤ p - 3 by linarith only [hp3])
    (show p - 3 ≤ 5 / 4 by linarith only [hp4]) hY).1
  have hLK : L = (K / M) * B := by dsimp only [L, K]; field_simp [hM.ne']
  have hK : 0 < K := by
    apply (div_pos_iff_of_pos_right hM).mp
    have he : K / M = 1 - (p - 3) * (1 - M) / M := by
      dsimp only [K]
      field_simp [hM.ne']
      <;> ring
    rw [he]
    exact hlin
  have hpaid' : m * M * J * n < G * H * K * B := hpaid
  have hB : 0 < B := by
    by_contra hbad
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hG hH) hK.le) (le_of_not_gt hbad)
    have hnonneg : 0 ≤ m * M * J * n := by positivity
    linarith only [hpaid', hnonpos, hnonneg]
  have hL : 0 ≤ L := by rw [hLK]; exact mul_nonneg (div_pos hK hM).le hB.le
  have hcurv : L ≤ skewPowerRemainder p w 1 Y :=
    shortEndpoint_paid hp3 hp4 hw0 hw1 hY hY1 hB.le le_rfl
  have hc : m * n < (G * H * K * B) / (J * M) :=
    (lt_div_iff₀ (mul_pos hJ hM)).mpr (by nlinarith only [hpaid'])
  have he : (G * H * K * B) / (J * M) = ((G / J) * H) * L := by
    rw [hLK]
    field_simp [hJ.ne', hM.ne']
    <;> ring
  rw [he] at hc
  have hmBound : m * n ≤ (A * u) * L :=
    hc.le.trans (mul_le_mul_of_nonneg_right hcoefficient hL)
  have hscalar : m / u ≤ (A / n) * L := by
    apply (div_le_iff₀ hu).mpr
    have h := (le_div_iff₀ hn).mpr hmBound
    convert h using 1 <;> ring
  exact hscalar.trans (mul_le_mul_of_nonneg_left hcurv (div_nonneg hA hn.le))

/-- Transport a powered coefficient price through the exact reference normalization. -/
theorem input_coefficient_times_lower_volume {p A u D G J H : ℝ}
    (hu : 0 < u) (hG : 0 ≤ G) (hJ : 0 < J)
    (hcoef : G / J ≤ A * u ^ (p - 1)) (hvolume : H ≤ D * u ^ (2 : ℕ))
    (hnorm : u ^ p * D = 1) :
    (G / J) * H ≤ A * u := by
  have hscale := mul_le_mul_of_nonneg_left hvolume (div_nonneg hG hJ.le)
  have hcoef' := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ D * u ^ (2 : ℕ) by
      have hD : 0 < D := by
        have hpow : 0 < u ^ p := Real.rpow_pos_of_pos hu p
        apply (mul_pos_iff_of_pos_left hpow).mp
        rw [hnorm]
        norm_num
      positivity)
  have hid : (A * u ^ (p - 1)) * (D * u ^ (2 : ℕ)) = A * u := by
    have hpowers : u ^ (p - 1) * u = u ^ p := by
      rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
    calc
      _ = A * (u ^ (p - 1) * u) * D * u := by ring
      _ = A * (u ^ p * D) * u := by rw [hpowers]; ring
      _ = _ := by rw [hnorm]; ring
  exact (hscale.trans hcoef').trans_eq hid

end HlawkaSchatten.AboveExponent.Uniform
