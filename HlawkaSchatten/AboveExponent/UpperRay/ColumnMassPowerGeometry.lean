module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnHalfReserveV2

/-! Actual same-column mass to power and negative-pair caps, including coordinate zero. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column_member_power_mass_bound {p w : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hw : 0 ≤ w) (hmass : w ^ p ≤ 1) : w ^ (p - 1) ≤ (w ^ p) ^ (13 / 17 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hratio : (13 / 17 : ℝ) ≤ (p - 1) / p := by
    apply (le_div_iff₀ hp0).mpr
    linarith only [hp]
  have h := Real.rpow_le_rpow_of_exponent_ge' (Real.rpow_nonneg hw p) hmass
    (by norm_num : (0 : ℝ) ≤ 13 / 17) hratio
  rw [← Real.rpow_mul hw] at h
  have he : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  rw [he] at h
  exact h

theorem entryColumnBreak_antitone : AntitoneOn entryColumnBreak (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have h := Real.rpow_le_rpow hx hxy (by norm_num : (0 : ℝ) ≤ 4 / 17)
  unfold entryColumnBreak
  linarith only [h]

theorem column_negative_loss_mass_bound {p w z X0 : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hX0 : X0 ∈ Icc (1 / 2 : ℝ) 1)
    (hw : 0 ≤ w) (hmass : X0 ≤ w ^ p) (hz : 0 ≤ z)
    (hgeometry : w + (57 / 100 : ℝ) * z ≤ 1) :
    z ^ (p - 1) ≤ entryColumnBreak X0 ^ (13 / 4 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hXpos : 0 < X0 := by linarith only [hX0.1]
  have hraise := Real.rpow_le_rpow hXpos.le hmass (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul hw, mul_one_div_cancel hp0.ne', Real.rpow_one] at hraise
  have hinv : 1 / p ≤ (4 / 17 : ℝ) := by
    apply (div_le_iff₀ hp0).mpr
    linarith only [hp]
  have hfixed := Real.rpow_le_rpow_of_exponent_ge hXpos hX0.2 hinv
  have hroot := hfixed.trans hraise
  have hzcap : z ≤ entryColumnBreak X0 := by
    unfold entryColumnBreak
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 57 / 100)).mpr
    linarith only [hroot, hgeometry]
  have hbreak0 := entry_column_break_nonneg (show X0 ∈ Icc (0 : ℝ) 1 from ⟨hXpos.le, hX0.2⟩)
  have hbreakHalf := entryColumnBreak_antitone (by norm_num : (0 : ℝ) ≤ 1 / 2) hXpos.le hX0.1
  have hbreak1 : entryColumnBreak X0 ≤ 1 := by linarith only [hbreakHalf, column_half_break_lt54]
  have hfirst := Real.rpow_le_rpow hz hzcap (show 0 ≤ p - 1 by linarith only [hp])
  have hsecond := Real.rpow_le_rpow_of_exponent_ge' hbreak0 hbreak1
    (by norm_num : (0 : ℝ) ≤ 13 / 4) (show (13 / 4 : ℝ) ≤ p - 1 by linarith only [hp])
  exact hfirst.trans hsecond

end HlawkaSchatten.AboveExponent.UpperRay
