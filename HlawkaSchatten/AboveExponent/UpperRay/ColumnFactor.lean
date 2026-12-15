module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnLogFactorV2

/-! Original .91 column-loss factor on the entire closed upper ray. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def columnFactor (rho Y p : ℝ) : ℝ :=
  ((p - 1) / p) * columnDecay rho p / (1 - Y * columnDecay rho p) ^ (1 / p)

theorem columnLogFactor_exp {rho Y p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    Real.exp (columnLogFactor rho Y p) = columnFactor rho Y p := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hbounds := column_decay_base_bounds hp hrho hrho1 hY
  let B := 1 - Y * columnDecay rho p
  have hB : 0 < B := by dsimp only [B]; linarith only [hbounds.2.2.1]
  change Real.exp (Real.log (p - 1) - Real.log p + (p - 17 / 4) * Real.log rho -
    (1 / p) * Real.log B) = ((p - 1) / p) * columnDecay rho p / B ^ (1 / p)
  rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log hs0, Real.exp_log hp0,
    Real.rpow_def_of_pos hB]
  change ((p - 1) / p) * Real.exp ((p - 17 / 4) * Real.log rho) /
      Real.exp ((1 / p) * Real.log B) = ((p - 1) / p) * Real.exp ((p - 17 / 4) * Real.log rho) /
        Real.exp (Real.log B * (1 / p))
  rw [mul_comm (1 / p) (Real.log B)]

theorem columnFactor_initial {rho Y : ℝ} (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    columnFactor rho Y (17 / 4 : ℝ) < (91 / 100 : ℝ) := by
  have hbase : (3 / 5 : ℝ) ≤ 1 - Y := by linarith only [hY.2]
  have hpos : 0 < 1 - Y := by linarith only [hY.2]
  have hr := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 / 5) hbase
    (by norm_num : (0 : ℝ) ≤ 4 / 17)
  have hroot := original_column_loss_root_lower.trans hr
  norm_num [columnFactor, columnDecay]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hpos (4 / 17 : ℝ))).mpr
  nlinarith only [hroot]

theorem columnFactor_upper {rho Y p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    columnFactor rho Y p < (91 / 100 : ℝ) := by
  have hm := columnLogFactor_antitone hrho hrho1 hY (le_refl (17 / 4 : ℝ)) hp hp
  have he := Real.exp_le_exp.mpr hm
  rw [columnLogFactor_exp hp hrho hrho1 hY,
    columnLogFactor_exp (le_refl (17 / 4 : ℝ)) hrho hrho1 hY] at he
  exact he.trans_lt (columnFactor_initial hY)

theorem column_loss_factor_upper {rho Y p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    (1 - 1 / p) * rho ^ (p - 17 / 4) /
      (1 - Y * rho ^ (p - 17 / 4)) ^ (1 / p) < (91 / 100 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  have he : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
  have hr : rho ^ (p - 17 / 4) = columnDecay rho p := by
    rw [Real.rpow_def_of_pos hrho]
    unfold columnDecay
    congr 1
    ring
  rw [he, hr]
  exact columnFactor_upper hp hrho hrho1 hY

end HlawkaSchatten.AboveExponent.UpperRay
