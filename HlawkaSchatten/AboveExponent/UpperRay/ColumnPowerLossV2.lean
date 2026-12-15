module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFactor

/-! Actual power mean-value transport for the original global column estimate, all zero-mass cases included. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem rpow_column_loss_tangent {p t : ℝ} (hp : 1 < p) (ht : t ∈ Ioc (0 : ℝ) 1) :
    1 - t ^ (1 - 1 / p) ≤ (1 - 1 / p) * (1 - t) * t ^ (-(1 / p)) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq : 0 ≤ 1 - 1 / p := by
    have h := (div_lt_one hp0).mpr hp
    linarith only [h]
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => y ^ (1 - 1 / p)) ((1 - 1 / p) * x ^ (-(1 / p))) x := by
    have h := (hasDerivAt_id x).rpow_const (p := (1 - 1 / p)) (Or.inl hx.ne')
    simp only [id_eq, one_mul] at h
    rw [show (1 - 1 / p) - 1 = -(1 / p) by ring] at h
    exact h
  by_cases he : t = 1
  · simp only [he, Real.one_rpow, sub_self, mul_zero, zero_mul, le_refl]
  · have hlt : t < 1 := lt_of_le_of_ne ht.2 he
    have hcont : ContinuousOn (fun y : ℝ => y ^ (1 - 1 / p)) (Icc t 1) := by
      intro x hx
      exact (hderiv x (ht.1.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun y : ℝ => y ^ (1 - 1 / p)) (fun y : ℝ => (1 - 1 / p) * y ^ (-(1 / p)))
      hlt hcont (fun y hy => hderiv y (ht.1.trans hy.1))
    have hpow := Real.rpow_le_rpow_of_nonpos ht.1 hx.1.le (neg_nonpos.mpr (one_div_nonneg.mpr hp0.le))
    have hm := mul_le_mul_of_nonneg_left hpow hq
    rw [hslope, Real.one_rpow] at hm
    have hsub := (div_le_iff₀ (show 0 < 1 - t by linarith only [hlt])).mp hm
    nlinarith only [hsub]

theorem column_power_loss_lower {rho Y p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    1 - (91 / 100 : ℝ) * Y ≤ (1 - Y * rho ^ (p - 17 / 4)) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hbounds := column_decay_base_bounds hp hrho hrho1 hY
  let B := 1 - Y * columnDecay rho p
  have hB : 0 < B := by dsimp only [B]; linarith only [hbounds.2.2.1]
  have hB1 : B ≤ 1 := hbounds.2.2.2
  have hMVT := rpow_column_loss_tangent (by linarith only [hp] : 1 < p) ⟨hB, hB1⟩
  have hfactor := columnFactor_upper hp hrho hrho1 hY
  have hscale := mul_le_mul_of_nonneg_left hfactor.le hY.1
  have hq : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
  have he : (1 - 1 / p) * (1 - B) * B ^ (-(1 / p)) = Y * columnFactor rho Y p := by
    rw [Real.rpow_neg hB.le, hq]
    dsimp only [columnFactor, B]
    simp only [div_eq_mul_inv]
    ring
  rw [he] at hMVT
  have hresult : 1 - (91 / 100 : ℝ) * Y ≤ B ^ (1 - 1 / p) := by linarith only [hMVT, hscale]
  have hr : rho ^ (p - 17 / 4) = columnDecay rho p := by
    rw [Real.rpow_def_of_pos hrho]
    unfold columnDecay
    congr 1
    ring
  rw [hr]
  exact hresult

theorem column_actual_head_power_lower {rho Y p b mass : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ))
    (hb : 0 ≤ b) (hunit : b ^ p + mass = 1) (hmass : mass ≤ Y * rho ^ (p - 17 / 4)) :
    1 - (91 / 100 : ℝ) * Y ≤ b ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq : 0 ≤ 1 - 1 / p := by
    have h := (div_lt_one hp0).mpr (show 1 < p by linarith only [hp])
    linarith only [h]
  have hbounds := column_decay_base_bounds hp hrho hrho1 hY
  have hr : rho ^ (p - 17 / 4) = columnDecay rho p := by
    rw [Real.rpow_def_of_pos hrho]
    unfold columnDecay
    congr 1
    ring
  have hbase : 0 ≤ 1 - Y * rho ^ (p - 17 / 4) := by
    rw [hr]
    linarith only [hbounds.2.2.1]
  have hpow := Real.rpow_le_rpow hbase
    (show 1 - Y * rho ^ (p - 17 / 4) ≤ b ^ p by linarith only [hunit, hmass]) hq
  rw [← Real.rpow_mul hb] at hpow
  have he : p * (1 - 1 / p) = p - 1 := by field_simp [hp0.ne']
  rw [he] at hpow
  exact (column_power_loss_lower hp hrho hrho1 hY).trans hpow

end HlawkaSchatten.AboveExponent.UpperRay
