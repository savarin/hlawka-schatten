/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.ProjectedCurvature
public import HlawkaSchatten.AboveExponent.Comparison.CurvatureIdentities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

/-!
# Normalized projected curvature

The charged-side cubic loss is absorbed by the exact unit-moment
reserve. The discriminant argument uses polynomial arithmetic only.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

private theorem projection_variance_identity (pi t : Fin 3 → ℝ) (mu : ℝ)
    (hsum : ∑ i, pi i = 1) (hmean : ∑ i, pi i * t i = mu) :
    (∑ i, pi i * (t i - mu) ^ 2) =
      (∑ i, pi i * (t i - 1) ^ 2) - (1 - mu) ^ 2 := by
  have hleft (i : Fin 3) : pi i * (t i - mu) ^ 2 =
      pi i * (t i) ^ 2 - 2 * mu * (pi i * t i) + mu ^ 2 * pi i := by ring
  have hright (i : Fin 3) : pi i * (t i - 1) ^ 2 =
      pi i * (t i) ^ 2 - 2 * (pi i * t i) + pi i := by ring
  simp_rw [hleft, hright]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum, hmean]
  ring

private theorem projection_quadratic_guard {A B alpha d : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hguard : alpha ^ 2 ≤ 4 * A * B) :
    alpha * d ≤ A + B * d ^ 2 := by
  have hprod : 0 ≤ 4 * B * (A + B * d ^ 2 - alpha * d) := by
    nlinarith only [sq_nonneg (2 * B * d - alpha), hguard]
  by_contra hn
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 4 * B)
    (sub_neg.mpr (lt_of_not_ge hn))
  linarith only [hprod, hneg]

private theorem projection_charged_bound
    (pi t d c : Fin 3 → ℝ) (mu H alpha k g m0 : ℝ)
    (hpi : ∀ i, 0 ≤ pi i) (hsum : ∑ i, pi i = 1)
    (hmean : ∑ i, pi i * t i = mu) (hd : ∀ i, 0 ≤ d i)
    (hdsq : ∀ i, (d i) ^ 2 ≤ (t i - 1) ^ 2)
    (hcharge : ∀ i, d i * (t i - 1) ^ 2 = (d i) ^ 3)
    (hpoint : ∀ i, H - alpha * d i ≤ c i)
    (hk : 0 < k) (hkH : k ≤ H) (hg : 0 < g) (hm0 : 0 < m0)
    (hmass : ∀ i, m0 ≤ pi i)
    (hpoly : alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m0)
    (hreserve : g * (∑ i, pi i * (d i) ^ 2) ≤ 1 - mu) :
    k * (∑ i, pi i * (t i - mu) ^ 2) ≤ ∑ i, pi i * c i * (t i - 1) ^ 2 := by
  let Q2 : ℝ := ∑ i, pi i * (t i - 1) ^ 2
  let Qc : ℝ := ∑ i, pi i * (d i) ^ 2
  let Q3 : ℝ := ∑ i, pi i * (d i) ^ 3
  have hQc0 : 0 ≤ Qc := Finset.sum_nonneg fun i _ => mul_nonneg (hpi i) (sq_nonneg _)
  have hQc2 : Qc ≤ Q2 := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hdsq i) (hpi i)
  have hA : 0 ≤ H - k := sub_nonneg.mpr hkH
  have hB : 0 < k * g ^ 2 * m0 := by positivity
  have hsmall (i : Fin 3) : m0 * (d i) ^ 2 ≤ Qc := by
    apply le_trans (mul_le_mul_of_nonneg_right (hmass i) (sq_nonneg _))
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hpi j) (sq_nonneg _))
      (Finset.mem_univ i)
  have hdelta (i : Fin 3) : alpha * d i ≤ H - k + k * g ^ 2 * Qc := by
    have hg' : alpha ^ 2 ≤ 4 * (H - k) * (k * g ^ 2 * m0) := by
      nlinarith only [hpoly]
    have hq := projection_quadratic_guard hA hB hg' (d := d i)
    have ht := mul_le_mul_of_nonneg_left (hsmall i) (by positivity : 0 ≤ k * g ^ 2)
    nlinarith only [hq, ht]
  have hQ3 : alpha * Q3 ≤ (H - k + k * g ^ 2 * Qc) * Qc := by
    calc
      _ = ∑ i, alpha * (pi i * (d i) ^ 3) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (H - k + k * g ^ 2 * Qc) * (pi i * (d i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _hi
        convert! mul_le_mul_of_nonneg_right (hdelta i)
          (mul_nonneg (hpi i) (sq_nonneg (d i))) using 1 <;> ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hcost : H * Q2 - alpha * Q3 ≤ ∑ i, pi i * c i * (t i - 1) ^ 2 := by
    calc
      _ = ∑ i, (H * (pi i * (t i - 1) ^ 2) - alpha * (pi i * (d i) ^ 3)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _hi
        have hc := mul_le_mul_of_nonneg_left (hpoint i)
          (mul_nonneg (hpi i) (sq_nonneg (t i - 1)))
        calc
          _ = pi i * (H - alpha * d i) * (t i - 1) ^ 2 := by
            rw [← hcharge i]
            ring
          _ ≤ _ := by nlinarith only [hc]
  have hres : g * Qc ≤ 1 - mu := hreserve
  have hres0 : 0 ≤ 1 - mu := le_trans (mul_nonneg hg.le hQc0) hres
  have hsquare : g ^ 2 * Qc ^ 2 ≤ (1 - mu) ^ 2 := by
    have ht := mul_nonneg (sub_nonneg.mpr hres)
      (add_nonneg hres0 (mul_nonneg hg.le hQc0))
    nlinarith only [ht]
  have ha := mul_le_mul_of_nonneg_left hQc2 hA
  have hb := mul_le_mul_of_nonneg_left hsquare hk.le
  rw [projection_variance_identity pi t mu hsum hmean]
  change k * (Q2 - (1 - mu) ^ 2) ≤ _
  nlinarith only [hcost, hQ3, ha, hb]

private theorem projection_fallback_bound (pi t c : Fin 3 → ℝ) (mu k : ℝ)
    (hpi : ∀ i, 0 ≤ pi i) (hsum : ∑ i, pi i = 1)
    (hmean : ∑ i, pi i * t i = mu) (hk : 0 ≤ k) (hc : ∀ i, k ≤ c i) :
    k * (∑ i, pi i * (t i - mu) ^ 2) ≤ ∑ i, pi i * c i * (t i - 1) ^ 2 := by
  rw [projection_variance_identity pi t mu hsum hmean]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (hc i) (mul_nonneg (hpi i) (sq_nonneg (t i - 1)))
  have hsub := mul_nonneg hk (sq_nonneg (1 - mu))
  have heq : (∑ i, k * (pi i * (t i - 1) ^ 2)) =
      k * (∑ i, pi i * (t i - 1) ^ 2) := (Finset.mul_sum _ _ _).symm
  have hcomm : (∑ i, c i * (pi i * (t i - 1) ^ 2)) =
      ∑ i, pi i * c i * (t i - 1) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [heq, hcomm] at hh
  nlinarith only [hh, hsub]

private noncomputable def projectionWeights (p : ℝ) (Y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (Y i) ^ p

private noncomputable def projectionRatios (X Y : Fin 3 → ℝ) (i : Fin 3) : ℝ := X i / Y i

private theorem projection_power_two (p : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (p - 2) * y ^ 2 = y ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_add hy]
  congr 1
  ring

private theorem projection_ratio_square (p mu : ℝ) {x y : ℝ} (hy : 0 < y) :
    y ^ p * (x / y - mu) ^ 2 = y ^ (p - 2) * (x - mu * y) ^ 2 := by
  rw [← projection_power_two p hy]
  field_simp [hy.ne']
  <;> ring

private theorem projection_weight_sum (p : ℝ) (Y : Fin 3 → ℝ)
    (hY : ∀ i, 0 < Y i) (hYp : powerSum p Y = 1) :
    ∑ i, projectionWeights p Y i = 1 := by
  convert hYp using 1
  unfold powerSum projectionWeights
  apply Finset.sum_congr rfl
  intro i _hi
  rw [abs_of_pos (hY i)]

private theorem projection_mean (p : ℝ) (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i) :
    (∑ i, projectionWeights p Y i * projectionRatios X Y i) = powerPair p Y X := by
  unfold powerPair projectionWeights projectionRatios
  apply Finset.sum_congr rfl
  intro i _hi
  rw [abs_of_pos (hY i), ← projection_power_two p (hY i)]
  field_simp [(hY i).ne']
  <;> ring

private theorem projection_cost {p : ℝ} (hp : 2 < p) (v : ℝ)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1) :
    (∑ i, projectionWeights p Y i *
      skewPowerRemainder p v (projectionRatios X Y i) 1 * (projectionRatios X Y i - 1) ^ 2) =
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  rw [← sum_skewPowerRemainder_eq_unitDefects hp v X Y hXp hYp]
  apply Finset.sum_congr rfl
  intro i _hi
  have hs := skewPowerRemainder_scale hp (hY i).le v (X i / Y i) 1
  rw [mul_div_cancel₀ _ (hY i).ne', mul_one] at hs
  dsimp only [projectionWeights, projectionRatios]
  rw [hs, ← projection_power_two p (hY i)]
  field_simp [(hY i).ne']
  <;> ring

private theorem projection_defect {p : ℝ} (hp : 2 < p)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1) :
    (∑ i, projectionWeights p Y i *
      powerRemainder p (projectionRatios X Y i) 1 * (projectionRatios X Y i - 1) ^ 2) =
      1 - powerPair p Y X := by
  simpa only [skewPowerRemainder, zero_mul, sub_zero] using
    projection_cost hp 0 X Y hY hXp hYp

private theorem projection_variance (p : ℝ) (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i) :
    (∑ i, projectionWeights p Y i * (projectionRatios X Y i - powerPair p Y X) ^ 2) =
      ∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _hi
  exact projection_ratio_square p (powerPair p Y X) (hY i)

private theorem projection_coordinate_le_one {p : ℝ} (hp : 0 < p)
    (X : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hXp : powerSum p X = 1) (i : Fin 3) :
    X i ≤ 1 := by
  have hsum : ∑ j, (X j) ^ p = 1 := by
    convert hXp using 1
    unfold powerSum
    apply Finset.sum_congr rfl
    intro j _hj
    rw [abs_of_nonneg (hX j)]
  have hle : (X i) ^ p ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hX j) p) (Finset.mem_univ i)
  by_contra hn
  have hgt := Real.one_lt_rpow (lt_of_not_ge hn) hp
  linarith

private theorem projection_remainder_mono {p a b : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hab : a ≤ b) : powerRemainder p a 1 ≤ powerRemainder p b 1 := by
  have hr (x : ℝ) : Continuous (fun t : ℝ => (1 - t) * |1 + t * (x - 1)| ^ (p - 2)) := by
    exact (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num) (hr a |>.intervalIntegrable _ _)
    (hr b |>.intervalIntegrable _ _)
  intro t ht
  have hbasea : 0 ≤ 1 + t * (a - 1) := by
    nlinarith [mul_nonneg ht.1 ha, ht.2]
  have hbaseb : 0 ≤ 1 + t * (b - 1) := by
    nlinarith [mul_nonneg ht.1 (le_trans ha hab), ht.2]
  rw [abs_of_nonneg hbasea, abs_of_nonneg hbaseb]
  apply mul_le_mul_of_nonneg_left _ (by linarith [ht.2])
  exact Real.rpow_le_rpow hbasea (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)])
    (by linarith)

private theorem projection_remainder_zero {p : ℝ} (hp : 2 < p) :
    powerRemainder p 0 1 = (p - 1) / p := by
  simpa only [skewPowerRemainder, zero_mul, sub_zero, Real.one_rpow, mul_one, sub_zero] using
    skewPowerRemainder_zero_left hp (by norm_num : (0 : ℝ) ≤ 1) 0

private theorem projection_charge_facts (lower : Bool) (t : ℝ) :
    let d := if lower then max (1 - t) 0 else max (t - 1) 0
    0 ≤ d ∧ d ^ 2 ≤ (t - 1) ^ 2 ∧ d * (t - 1) ^ 2 = d ^ 3 := by
  cases lower
  · change 0 ≤ max (t - 1) 0 ∧ (max (t - 1) 0) ^ 2 ≤ (t - 1) ^ 2 ∧
      max (t - 1) 0 * (t - 1) ^ 2 = (max (t - 1) 0) ^ 3
    by_cases ht : 1 ≤ t
    · rw [max_eq_left (sub_nonneg.mpr ht)]
      exact ⟨sub_nonneg.mpr ht, le_refl _, by ring⟩
    · rw [max_eq_right (by linarith)]
      exact ⟨le_refl _, by nlinarith only [sq_nonneg (t - 1)], by ring⟩
  · change 0 ≤ max (1 - t) 0 ∧ (max (1 - t) 0) ^ 2 ≤ (t - 1) ^ 2 ∧
      max (1 - t) 0 * (t - 1) ^ 2 = (max (1 - t) 0) ^ 3
    by_cases ht : t ≤ 1
    · rw [max_eq_left (sub_nonneg.mpr ht)]
      exact ⟨sub_nonneg.mpr ht, by nlinarith only [sq_nonneg (t - 1)], by ring⟩
    · rw [max_eq_right (by linarith)]
      exact ⟨le_refl _, by nlinarith only [sq_nonneg (t - 1)], by ring⟩

private theorem projection_reserve {p : ℝ} (hp : 2 < p)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1) (lower : Bool) :
    (if lower then (p - 1) / p else (p - 1) / 2) *
      (∑ i, projectionWeights p Y i *
        (if lower then max (1 - projectionRatios X Y i) 0 else max (projectionRatios X Y i - 1) 0) ^ 2) ≤
      1 - powerPair p Y X := by
  rw [← projection_defect hp X Y hY hXp hYp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _hi
  have ht : 0 ≤ projectionRatios X Y i := div_nonneg (hX i) (hY i).le
  have hpi : 0 ≤ projectionWeights p Y i := Real.rpow_nonneg (hY i).le _
  cases lower
  · change ((p - 1) / 2) * (projectionWeights p Y i *
      (max (projectionRatios X Y i - 1) 0) ^ 2) ≤
        projectionWeights p Y i * powerRemainder p (projectionRatios X Y i) 1 *
          (projectionRatios X Y i - 1) ^ 2
    by_cases hti : 1 ≤ projectionRatios X Y i
    · rw [max_eq_left (sub_nonneg.mpr hti)]
      have hh := projection_remainder_mono hp (by norm_num : (0 : ℝ) ≤ 1) hti
      rw [powerRemainder_self, abs_one, Real.one_rpow, mul_one] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh
        (mul_nonneg hpi (sq_nonneg (projectionRatios X Y i - 1)))]
    · rw [max_eq_right (by linarith)]
      have hh := powerRemainder_nonneg (by linarith : 1 ≤ p) (projectionRatios X Y i) 1
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        mul_nonneg (mul_nonneg hpi hh) (sq_nonneg (projectionRatios X Y i - 1))
  · change ((p - 1) / p) * (projectionWeights p Y i *
      (max (1 - projectionRatios X Y i) 0) ^ 2) ≤
        projectionWeights p Y i * powerRemainder p (projectionRatios X Y i) 1 *
          (projectionRatios X Y i - 1) ^ 2
    have hh := projection_remainder_mono hp (a := 0) (by norm_num) ht
    rw [projection_remainder_zero hp] at hh
    have hd : (max (1 - projectionRatios X Y i) 0) ^ 2 ≤
        (projectionRatios X Y i - 1) ^ 2 :=
      (projection_charge_facts true (projectionRatios X Y i)).2.1
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have hg : 0 ≤ (p - 1) / p := (div_pos hp1 hp0).le
    have h1 := mul_le_mul_of_nonneg_left hd (mul_nonneg hg hpi)
    have h2 := mul_le_mul_of_nonneg_left hh
      (mul_nonneg hpi (sq_nonneg (projectionRatios X Y i - 1)))
    nlinarith only [h1, h2]

private theorem projection_support_lift {p : ℝ} (hp : 2 < p) (v k : ℝ)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hbound : k * (∑ i, projectionWeights p Y i *
        (projectionRatios X Y i - powerPair p Y X) ^ 2) ≤
      ∑ i, projectionWeights p Y i * skewPowerRemainder p v (projectionRatios X Y i) 1 *
        (projectionRatios X Y i - 1) ^ 2) :
    k * (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) ≤
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  rw [← projection_variance p X Y hY, ← projection_cost hp v X Y hY hXp hYp]
  exact hbound

theorem skewSupport_projected_variance_lower {p v k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureLowerAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / p) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p) :
    k * (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) ≤
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  apply projection_support_lift hp v k X Y hY hXp hYp
  apply projection_charged_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => max (1 - projectionRatios X Y i) 0)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1)
    (powerPair p Y X) (curvatureHalfWeight p v) (curvatureLowerAlpha p v) k
    ((p - 1) / p) m0
  · intro i
    exact Real.rpow_nonneg (hY i).le p
  · exact projection_weight_sum p Y hY hYp
  · exact projection_mean p X Y hY
  · intro i
    exact le_max_right _ _
  · intro i
    exact (projection_charge_facts true (projectionRatios X Y i)).2.1
  · intro i
    exact (projection_charge_facts true (projectionRatios X Y i)).2.2
  · intro i
    exact skewPowerRemainder_projected_lower hp hp3 hv0 hv1 (div_nonneg (hX i) (hY i).le)
  · exact hk
  · exact hkH
  · exact div_pos hp1 hp0
  · exact hm0
  · exact hmass
  · exact hpoly
  · exact projection_reserve hp X Y hX hY hXp hYp true

theorem skewSupport_projected_variance_upper {p v k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureUpperAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / 2) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p) :
    k * (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) ≤
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  have hp1 : 0 < p - 1 := by linarith
  apply projection_support_lift hp v k X Y hY hXp hYp
  apply projection_charged_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => max (projectionRatios X Y i - 1) 0)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1)
    (powerPair p Y X) (curvatureHalfWeight p v) (curvatureUpperAlpha p v) k
    ((p - 1) / 2) m0
  · intro i
    exact Real.rpow_nonneg (hY i).le p
  · exact projection_weight_sum p Y hY hYp
  · exact projection_mean p X Y hY
  · intro i
    exact le_max_right _ _
  · intro i
    exact (projection_charge_facts false (projectionRatios X Y i)).2.1
  · intro i
    exact (projection_charge_facts false (projectionRatios X Y i)).2.2
  · intro i
    exact skewPowerRemainder_projected_upper hp hp3 hv0 hv1 (div_nonneg (hX i) (hY i).le)
  · exact hk
  · exact hkH
  · exact div_pos hp1 (by norm_num)
  · exact hm0
  · exact hmass
  · exact hpoly
  · exact projection_reserve hp X Y hX hY hXp hYp false

theorem skewSupport_projected_fallback_lower {p v : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hk : 0 ≤ curvatureHalfWeight p v - curvatureLowerAlpha p v)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1) :
    (curvatureHalfWeight p v - curvatureLowerAlpha p v) *
      (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) ≤
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  apply projection_support_lift hp v _ X Y hY hXp hYp
  apply projection_fallback_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1) (powerPair p Y X)
    (curvatureHalfWeight p v - curvatureLowerAlpha p v)
  · intro i
    exact Real.rpow_nonneg (hY i).le p
  · exact projection_weight_sum p Y hY hYp
  · exact projection_mean p X Y hY
  · exact hk
  · intro i
    have ht : 0 ≤ projectionRatios X Y i := div_nonneg (hX i) (hY i).le
    have hpoint := skewPowerRemainder_projected_lower hp hp3 hv0 hv1 ht
    have ha : 0 ≤ curvatureLowerAlpha p v := by
      have h1 : 0 ≤ p - 1 := by linarith
      have h2 : 0 ≤ p - 2 := by linarith
      have h3 : 0 ≤ 1 - 2 * v := by linarith
      have h4 : 0 ≤ 3 - p := by linarith
      unfold curvatureLowerAlpha
      positivity
    have hmax : max (1 - projectionRatios X Y i) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hmax ha
    nlinarith only [hpoint, hh]

theorem skewSupport_projected_fallback_upper {p v y0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hy0 : 0 < y0)
    (hk : 0 ≤ curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, y0 ≤ Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1) :
    (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1)) *
      (∑ i, (Y i) ^ (p - 2) * (X i - powerPair p Y X * Y i) ^ 2) ≤
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  have hYP (i : Fin 3) : 0 < Y i := lt_of_lt_of_le hy0 (hY i)
  have hp0 : 0 < p := by linarith
  have hy01 : y0 ≤ 1 := le_trans (hY 0)
    (projection_coordinate_le_one hp0 Y (fun i => (hYP i).le) hYp 0)
  apply projection_support_lift hp v _ X Y hYP hXp hYp
  apply projection_fallback_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1) (powerPair p Y X)
    (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1))
  · intro i
    exact Real.rpow_nonneg (hYP i).le p
  · exact projection_weight_sum p Y hYP hYp
  · exact projection_mean p X Y hYP
  · exact hk
  · intro i
    have ht : 0 ≤ projectionRatios X Y i := div_nonneg (hX i) (hYP i).le
    have hpoint := skewPowerRemainder_projected_upper hp hp3 hv0 hv1 ht
    have ha : 0 ≤ curvatureUpperAlpha p v := by
      have h1 : 0 ≤ p - 1 := by linarith
      have h2 : 0 ≤ p - 2 := by linarith
      have h3 : 0 ≤ 2 * v - 1 := by linarith
      unfold curvatureUpperAlpha
      positivity
    have htbound : projectionRatios X Y i ≤ 1 / y0 := by
      apply le_trans (div_le_div_of_nonneg_right
        (projection_coordinate_le_one hp0 X hX hXp i) (hYP i).le)
      exact one_div_le_one_div_of_le hy0 (hY i)
    have hcut : 0 ≤ 1 / y0 - 1 := sub_nonneg.mpr ((one_le_div hy0).mpr hy01)
    have hmax : max (projectionRatios X Y i - 1) 0 ≤ 1 / y0 - 1 :=
      max_le (by linarith) hcut
    have hh := mul_le_mul_of_nonneg_left hmax ha
    nlinarith only [hpoint, hh]

end HlawkaSchatten.AboveExponent
