module

public import HlawkaSchatten.AboveExponent.UpperRay.PairRowSelectionV2
public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairActual

/-! Original actual pair-row coefficient, global and short bounds on the same coordinates. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem pair_actual_row_coefficient {p P b S C r v0 v1 : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hP : 0 < P) (hS : 0 ≤ S)
    (hb : (116 / 125 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hfloor : (625 / 1000 : ℝ) * S ≤ b * P)
    (hC : 0 < C) (hC1 : C ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ (3 / 20 : ℝ))
    (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1)
    (hv0 : |v0| ≤ (69 / 100 : ℝ)) (hv1 : |v1| ≤ (69 / 100 : ℝ))
    (hshort : P ≤ (98 / 100 : ℝ) → ∃ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      P = shortPairTableP j t ∧ shortPairHeadFloor (shortPairTableR j t) ≤ b ∧
      |v0| ≤ shortPairTableR j t ∧ |v1| ≤ shortPairTableR j t) :
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let Z := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
    let L := 1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))
    ∃ k : ℝ, 0 ≤ k ∧ k < (196 / 1000 : ℝ) ∧ k * S < (286 / 1000 : ℝ) ∧
      P * L ≤ F * k * (P ^ 2 * Z) := by
  let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  let Z := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
  let L := 1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))
  let G0 := pairFirstBase (69 / 100 : ℝ) (116 / 125 : ℝ) +
    pairSecondBase (69 / 100 : ℝ) (116 / 125 : ℝ)
  let G1 := (116 / 125 : ℝ) * pairFirstBase (69 / 100 : ℝ) (116 / 125 : ℝ) +
    pairSecondBase (69 / 100 : ℝ) (116 / 125 : ℝ)
  have hG0 : 0 ≤ G0 := by dsimp only [G0, pairFirstBase, pairSecondBase]; positivity
  have hG1 : 0 ≤ G1 := by dsimp only [G1, pairFirstBase, pairSecondBase]; positivity
  have hbpos : 0 < b := by linarith only [hb]
  have hquad := pair_actual_uniform_quadratic hp (le_refl (116 / 125 : ℝ)) hb hb1 hC hC1
    hr hr1 hunit hactual hv0 hv1 (by norm_num : (3 / 20 : ℝ) < 69 / 100)
    (by norm_num : (69 / 100 : ℝ) ≤ 693 / 1000)
  change L ≤ F * G0 * Z ∧ b * L ≤ F * G1 * Z at hquad
  by_cases hPshort : P ≤ (98 / 100 : ℝ)
  · obtain ⟨j, t, ht, hPeq, hhead, hvR0, hvR1⟩ := hshort hPshort
    have hlocal := short_pair_actual_table_budget j ht hp hhead hb1 hC hC1 hr hr1 hunit
      hactual hvR0 hvR1
    change L ≤ F * shortPairBudget (shortPairTableR j t) * Z ∧
      shortPairBudget (shortPairTableR j t) < (196 / 1000 : ℝ) * shortPairTableP j t at hlocal
    have hrange := short_pair_table_ranges j ht
    have hR0 : 0 ≤ shortPairTableR j t := by linarith only [hrange.2.2.2.1]
    have hRrange : shortPairTableR j t ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ) :=
      ⟨by linarith only [hrange.2.2.2.1], hrange.2.2.2.2⟩
    have hfloor0 : 0 ≤ shortPairHeadFloor (shortPairTableR j t) :=
      (Real.rpow_pos_of_pos (shortPairHeadBase_pos hRrange) (4 / 17 : ℝ)).le
    have hKs : 0 ≤ shortPairBudget (shortPairTableR j t) := by
      unfold shortPairBudget pairFirstBase pairSecondBase
      positivity
    apply pair_row_coefficient_selection hP hbpos hS hG0 hG1 hKs original_global_pair_budgets.1
      original_global_pair_budgets.2 hfloor hquad.1 hquad.2
    intro _
    exact ⟨hlocal.1, by simpa only [hPeq] using hlocal.2⟩
  · apply pair_row_coefficient_selection (Ks := (0 : ℝ)) hP hbpos hS hG0 hG1 (by norm_num)
      original_global_pair_budgets.1 original_global_pair_budgets.2 hfloor hquad.1 hquad.2
    intro h
    exact (hPshort h).elim

end HlawkaSchatten.AboveExponent.UpperRay
