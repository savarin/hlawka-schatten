/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTResponseSupport

/-!
# Joint convexity of the original scalar support

Weighted geometric-mean concavity is proved by two-term Holder. Closed
zero weights and axes are retained throughout the original interpolation.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem geometric_mix {u a b A B H K : ℝ} (hu : 0 < u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    a * (H ^ (u / (u + 1)) * A ^ (1 / (u + 1))) +
      b * (K ^ (u / (u + 1)) * B ^ (1 / (u + 1))) ≤
    (a * H + b * K) ^ (u / (u + 1)) * (a * A + b * B) ^ (1 / (u + 1)) := by
  let r := u + 1
  let r' := (u + 1) / u
  let alpha := 1 / (u + 1)
  let beta := u / (u + 1)
  have hr1 : 1 < r := by dsimp only [r]; linarith only [hu]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hconj : r.HolderConjugate r' := by
    simpa only [Real.conjExponent, r, r', add_sub_cancel_right] using
      (Real.HolderConjugate.conjExponent hr1)
  have har : alpha * r = 1 := by dsimp only [alpha, r]; field_simp [hr0.ne']
  have hbr : beta * r' = 1 := by dsimp only [beta, r']; field_simp [hr0.ne', hu.ne']
  have hrinv : 1 / r = alpha := rfl
  have hr'inv : 1 / r' = beta := by dsimp only [r', beta]; field_simp [hr0.ne', hu.ne']
  have hsum : alpha + beta = 1 := by dsimp only [alpha, beta]; field_simp [hr0.ne']; ring
  have hweight (w Z T : ℝ) (hw : 0 ≤ w) (hZ : 0 ≤ Z) (hT : 0 ≤ T) :
      (w * Z) ^ alpha * (w * T) ^ beta = w * (T ^ beta * Z ^ alpha) := by
    rw [Real.mul_rpow hw hZ, Real.mul_rpow hw hT]
    calc
      _ = (w ^ alpha * w ^ beta) * (T ^ beta * Z ^ alpha) := by ring
      _ = w ^ (alpha + beta) * (T ^ beta * Z ^ alpha) := by
        rw [Real.rpow_add' hw (by rw [hsum]; norm_num)]
      _ = _ := by rw [hsum, Real.rpow_one]
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ
    (![(a * A) ^ alpha, (b * B) ^ alpha] : Fin 2 → ℝ)
    (![(a * H) ^ beta, (b * K) ^ beta] : Fin 2 → ℝ) hconj
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_of_nonneg (Real.rpow_nonneg (mul_nonneg ha hA) alpha),
    abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hb hB) alpha),
    abs_of_nonneg (Real.rpow_nonneg (mul_nonneg ha hH) beta),
    abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hb hK) beta)] at hh
  rw [← Real.rpow_mul (mul_nonneg ha hA), ← Real.rpow_mul (mul_nonneg hb hB),
    ← Real.rpow_mul (mul_nonneg ha hH), ← Real.rpow_mul (mul_nonneg hb hK),
    har, hbr, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    hrinv, hr'inv, hweight a A H ha hA hH, hweight b B K hb hB hK] at hh
  exact hh.trans_eq (mul_comm _ _)

private theorem support_core_range {u x H : ℝ} (hu : 0 < u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hH : H ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (H ^ u * (1 - x ^ u)) ^ (1 / (u + 1)) ∧
      (H ^ u * (1 - x ^ u)) ^ (1 / (u + 1)) ≤ 1 := by
  have hxp : x ^ u ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hu.le
  have hHp : H ^ u ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hH.1 hH.2 hu.le
  have hA : 0 ≤ 1 - x ^ u := sub_nonneg.mpr hxp
  have hp0 := mul_nonneg (Real.rpow_nonneg hH.1 u) hA
  have hp1 : H ^ u * (1 - x ^ u) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hHp hA
    nlinarith only [hh, Real.rpow_nonneg hx.1 u]
  refine ⟨Real.rpow_nonneg hp0 _, ?_⟩
  simpa only [Real.one_rpow] using Real.rpow_le_rpow hp0 hp1
    (one_div_pos.mpr (by linarith only [hu] : 0 < u + 1)).le

/-- The original support is jointly convex in its two closed-domain arguments. -/
theorem positiveColumnSupport_convex_mix {u x y H K a b : ℝ} (hu : 1 < u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hH : H ∈ Set.Icc (0 : ℝ) 1) (hK : K ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    positiveColumnSupport u (a * x + b * y) (a * H + b * K) ≤
      a * positiveColumnSupport u x H + b * positiveColumnSupport u y K := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hur : 0 < u + 1 := by linarith only [hu0]
  let X := a * x + b * y
  let T := a * H + b * K
  let A := 1 - x ^ u
  let B := 1 - y ^ u
  have hX : X ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · have hh := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      dsimp only [X]
      nlinarith only [hh, hab]
  have hT : T ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg ha hH.1) (mul_nonneg hb hK.1)
    · have hh := add_le_add (mul_le_mul_of_nonneg_left hH.2 ha) (mul_le_mul_of_nonneg_left hK.2 hb)
      dsimp only [T]
      nlinarith only [hh, hab]
  have hA : 0 ≤ A := by
    have hh : x ^ u ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hu0.le
    dsimp only [A]; linarith only [hh]
  have hB : 0 ≤ B := by
    have hh : y ^ u ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hy.1 hy.2 hu0.le
    dsimp only [B]; linarith only [hh]
  have hXp := (convexOn_rpow hu.le).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hXp
  have hAB : a * A + b * B ≤ 1 - X ^ u := by
    dsimp only [A, B, X]
    nlinarith only [hXp, hab]
  have hcore (v z : ℝ) (hv : 0 ≤ v) (hz : 0 ≤ z) :
      (v ^ u * z) ^ (1 / (u + 1)) = v ^ (u / (u + 1)) * z ^ (1 / (u + 1)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hv u) hz, ← Real.rpow_mul hv]
    congr 1
    congr 1
    ring
  have hmix := geometric_mix hu0 ha hb hA hB hH.1 hK.1
  have hmon := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg (mul_nonneg ha hA) (mul_nonneg hb hB)) hAB
      (one_div_pos.mpr hur).le) (Real.rpow_nonneg hT.1 (u / (u + 1)))
  have hwhole : a * (H ^ u * A) ^ (1 / (u + 1)) +
      b * (K ^ u * B) ^ (1 / (u + 1)) ≤ (T ^ u * (1 - X ^ u)) ^ (1 / (u + 1)) := by
    rw [hcore H A hH.1 hA, hcore K B hK.1 hB,
      hcore T (1 - X ^ u) hT.1 (hAB.trans' (add_nonneg (mul_nonneg ha hA) (mul_nonneg hb hB)))]
    exact hmix.trans hmon
  have hcomp : 1 - (T ^ u * (1 - X ^ u)) ^ (1 / (u + 1)) ≤
      a * (1 - (H ^ u * A) ^ (1 / (u + 1))) + b * (1 - (K ^ u * B) ^ (1 / (u + 1))) := by
    nlinarith only [hwhole, hab]
  have hcx := (support_core_range hu0 hx hH).2
  have hcy := (support_core_range hu0 hy hK).2
  have hcX := (support_core_range hu0 hX hT).2
  have hR : 1 ≤ 1 + 1 / u := by linarith only [(one_div_pos.mpr hu0)]
  have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hcX) hcomp (by linarith only [hR] : 0 ≤ 1 + 1 / u)
  have hconv := (convexOn_rpow hR).2 (sub_nonneg.mpr hcx) (sub_nonneg.mpr hcy) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hpow.trans hconv

/-- Restricting the original joint support to H=k(1-x) is convex on the whole closed interval. -/
theorem positiveColumnSupport_affine_convex {u k : ℝ} (hu : 1 < u)
    (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => positiveColumnSupport u x (k * (1 - x))) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hH (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : k * (1 - z) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hk.1 (sub_nonneg.mpr hz.2)
    · have hh := mul_le_mul_of_nonneg_left (by linarith only [hz.1] : 1 - z ≤ 1) hk.1
      nlinarith only [hh, hk.2]
  have hh := positiveColumnSupport_convex_mix hu hx hy (hH x hx) (hH y hy) ha hb hab
  have he : a * (k * (1 - x)) + b * (k * (1 - y)) = k * (1 - (a * x + b * y)) := by
    calc
      _ = k * (a + b) - k * (a * x + b * y) := by ring
      _ = _ := by rw [hab]; ring
  rw [he] at hh
  simpa only [smul_eq_mul] using hh

end HlawkaSchatten.AboveExponent
