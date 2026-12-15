module

public import HlawkaSchatten.AboveExponent.UpperRay.PairGlobal

/-! Original smaller-of-two row coefficient, retaining the global weighted bound. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem pair_row_coefficient_selection {P b S G0 G1 Ks F Z L : ℝ}
    (hP : 0 < P) (hb : 0 < b) (hS : 0 ≤ S)
    (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hKs : 0 ≤ Ks)
    (hglobal0 : G0 < (196 / 1000 : ℝ) * (98 / 100 : ℝ))
    (hglobal1 : G1 < (625 / 1000 : ℝ) * (286 / 1000 : ℝ))
    (hfloor : (625 / 1000 : ℝ) * S ≤ b * P)
    (hL0 : L ≤ F * G0 * Z) (hL1 : b * L ≤ F * G1 * Z)
    (hshort : P ≤ (98 / 100 : ℝ) → L ≤ F * Ks * Z ∧ Ks < (196 / 1000 : ℝ) * P) :
    ∃ k : ℝ, 0 ≤ k ∧ k < (196 / 1000 : ℝ) ∧ k * S < (286 / 1000 : ℝ) ∧
      P * L ≤ F * k * (P ^ 2 * Z) := by
  let KG := min G0 (G1 / b)
  let K := if P ≤ (98 / 100 : ℝ) then min KG Ks else KG
  have hKG : 0 ≤ KG := le_min hG0 (div_nonneg hG1 hb.le)
  have hK : 0 ≤ K := by
    dsimp only [K]
    split_ifs
    · exact le_min hKG hKs
    · exact hKG
  have hKle : K ≤ KG := by
    dsimp only [K]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hK0 : K ≤ G0 := hKle.trans (min_le_left _ _)
  have hK1 : K ≤ G1 / b := hKle.trans (min_le_right _ _)
  have hLdiv : L ≤ F * (G1 / b) * Z := by
    apply (mul_le_mul_iff_left₀ hb).mp
    have he : F * (G1 / b) * Z * b = F * G1 * Z := by
      field_simp [hb.ne'] <;> ring
    rw [he]
    simpa only [mul_comm L b] using hL1
  have hLKG : L ≤ F * KG * Z := by
    rcases le_total G0 (G1 / b) with h | h
    · simpa only [KG, min_eq_left h] using hL0
    · simpa only [KG, min_eq_right h] using hLdiv
  have hLK : L ≤ F * K * Z := by
    dsimp only [K]
    split_ifs with hPshort
    · rcases le_total KG Ks with h | h
      · simpa only [min_eq_left h] using hLKG
      · simpa only [min_eq_right h] using (hshort hPshort).1
    · exact hLKG
  have hcap : K < (196 / 1000 : ℝ) * P := by
    by_cases hPshort : P ≤ (98 / 100 : ℝ)
    · have hKshort : K ≤ Ks := by simpa only [K, ite_eq_left hPshort] using min_le_right KG Ks
      exact hKshort.trans_lt (hshort hPshort).2
    · have hPbig : (98 / 100 : ℝ) < P := lt_of_not_ge hPshort
      have h := mul_lt_mul_of_pos_left hPbig (by norm_num : (0 : ℝ) < 196 / 1000)
      exact hK0.trans_lt (hglobal0.trans h)
  have hkb : K * b ≤ G1 := (le_div_iff₀ hb).mp hK1
  have hfo := mul_le_mul_of_nonneg_left hfloor hK
  have hkbP := mul_le_mul_of_nonneg_right hkb hP.le
  have hG1P := mul_lt_mul_of_pos_right hglobal1 hP
  have hweighted : K * S < (286 / 1000 : ℝ) * P := by
    nlinarith only [hfo, hkbP, hG1P]
  refine ⟨K / P, div_nonneg hK hP.le, (div_lt_iff₀ hP).mpr hcap, ?_, ?_⟩
  · have he : K / P * S = (K * S) / P := by ring
    rw [he]
    exact (div_lt_iff₀ hP).mpr hweighted
  · have he : F * (K / P) * (P ^ 2 * Z) = P * (F * K * Z) := by
      field_simp [hP.ne'] <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hLK hP.le

end HlawkaSchatten.AboveExponent.UpperRay
