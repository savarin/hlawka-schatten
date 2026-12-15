module

public import HlawkaSchatten.AboveExponent.UpperRay.PairUniformPowers

/-! Original Q7 second coefficient transport on the full closed ray. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def pairSecondScaled (p R b : ℝ) : ℝ :=
  ((p - 1) * ((3 / 20 : ℝ) * R / b) ^ (p - 1)) /
    (((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4))

noncomputable def pairSecondBase (R b0 : ℝ) : ℝ :=
  (13 / 4 : ℝ) * ((3 / 20 : ℝ) * R / b0) ^ (13 / 4 : ℝ)

theorem pair_second_scaled_at_base {p R b0 : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hR : 0 < R) (hb0 : 0 < b0)
    (hhalf : (3 / 20 : ℝ) * R / ((147 / 200 : ℝ) * b0) ≤ (1 / 2 : ℝ)) :
    pairSecondScaled p R b0 ≤ pairSecondBase R b0 := by
  let D : ℝ := p - 17 / 4
  let g : ℝ := (3 / 20 : ℝ) * R / b0
  let c : ℝ := g / (147 / 200 : ℝ)
  have hp0 : 0 < p := by linarith only [hp]
  have hg : 0 < g := by dsimp only [g]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hec : c = (3 / 20 : ℝ) * R / ((147 / 200 : ℝ) * b0) := by
    dsimp only [c, g]
    field_simp [hb0.ne'] <;> ring
  have hc1 : c ≤ (1 / 2 : ℝ) := by rw [hec]; exact hhalf
  have hdecay := pair_polynomial_growth_decay hp hc hc1
  have hEta : (147 / 200 : ℝ) ^ D ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) D).ne'
  have hepow : g ^ (p - 1) / (147 / 200 : ℝ) ^ D = g ^ (13 / 4 : ℝ) * c ^ D := by
    have hs : p - 1 = (13 / 4 : ℝ) + D := by dsimp only [D]; ring
    rw [hs, Real.rpow_add hg]
    dsimp only [c]
    rw [Real.div_rpow hg.le (by norm_num : (0 : ℝ) ≤ 147 / 200)]
    ring
  have he : pairSecondScaled p R b0 = pairSecondBase R b0 *
      ((p / (17 / 4 : ℝ)) * ((p - 1) / (13 / 4 : ℝ)) * c ^ D) := by
    calc
      _ = (p * (p - 1) / (17 / 4 : ℝ)) * (g ^ (p - 1) / (147 / 200 : ℝ) ^ D) := by
        dsimp only [pairSecondScaled, g, D]
        field_simp [hp0.ne', hEta] <;> ring
      _ = (p * (p - 1) / (17 / 4 : ℝ)) * (g ^ (13 / 4 : ℝ) * c ^ D) := by rw [hepow]
      _ = _ := by dsimp only [pairSecondBase, g]; ring
  rw [he]
  have hbase : 0 ≤ pairSecondBase R b0 := by unfold pairSecondBase; positivity
  simpa only [mul_one, D] using mul_le_mul_of_nonneg_left hdecay hbase

theorem pair_second_scaled_nonneg {p R b : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (hR : 0 ≤ R) (hb : 0 < b) :
    0 ≤ pairSecondScaled p R b := by
  unfold pairSecondScaled
  have hs : 0 ≤ p - 1 := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  exact div_nonneg (mul_nonneg hs (Real.rpow_nonneg (by positivity : 0 ≤ (3 / 20 : ℝ) * R / b) _)) (by positivity)

theorem pair_second_scaled_original_range {p R b b0 : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hR : 0 < R) (hR1 : R ≤ (693 / 1000 : ℝ)) (hb0 : (116 / 125 : ℝ) ≤ b0) (hb : b0 ≤ b) :
    pairSecondScaled p R b ≤ pairSecondBase R b0 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 0 ≤ p - 1 := by linarith only [hp]
  have hb0pos : 0 < b0 := by linarith only [hb0]
  have hbpos : 0 < b := hb0pos.trans_le hb
  have hratio := div_le_div_of_nonneg_left
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) hR.le) hb0pos hb
  have hpower := Real.rpow_le_rpow (by positivity : 0 ≤ (3 / 20 : ℝ) * R / b) hratio hs
  have hvar : pairSecondScaled p R b ≤ pairSecondScaled p R b0 := by
    unfold pairSecondScaled
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hs) (by positivity)
  exact hvar.trans (pair_second_scaled_at_base hp hR hb0pos (pair_second_ratio_half hR1 hb0))

end HlawkaSchatten.AboveExponent.UpperRay
