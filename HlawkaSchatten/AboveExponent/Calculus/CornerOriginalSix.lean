/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.CornerScalarCell
public import HlawkaSchatten.AboveExponent.Checks.CornerOriginalCells

/-!
# The original six closed corner intervals

Only the literal written corner table is used. All endpoints, scalar
comparisons and the common row-error denominator remain closed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The six original fixed comparisons cover every original low corner exponent. -/
theorem corner_original_six_contradiction {s a R Q ell : ℝ}
    (hslo : (17 / 10 : ℝ) ≤ s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (ha : (23 / 25 : ℝ) ≤ a) (hQ : 0 ≤ Q)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1)
    (hdelta : (57 / 200 : ℝ) * (s - 171 / 100) ≤ 1 - ell)
    (hangular : a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * R)
    (hnecessary : ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤
      Q ^ (s + 1) / (1 - 2 * Q ^ (s + 1))) : False := by
  have hs : 1 < s := by linarith only [hslo]
  have cell0 (hlo : (17 / 10 : ℝ) ≤ s) (hhi : s ≤ (43 / 25 : ℝ)) : False := by
    have hc := corner_original_cell_0
    exact corner_scalar_cell_contradiction (hi := (43 / 25 : ℝ)) (C := (13367 / 10000 : ℝ)) (Z := (157 / 5000 : ℝ))
      (r := (129 / 5000 : ℝ)) (d := (0 / 1 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell1 (hlo : (43 / 25 : ℝ) ≤ s) (hhi : s ≤ (87 / 50 : ℝ)) : False := by
    have hc := corner_original_cell_1
    exact corner_scalar_cell_contradiction (hi := (87 / 50 : ℝ)) (C := (13429 / 10000 : ℝ)) (Z := (357 / 10000 : ℝ))
      (r := (123 / 5000 : ℝ)) (d := (57 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell2 (hlo : (87 / 50 : ℝ) ≤ s) (hhi : s ≤ (89 / 50 : ℝ)) : False := by
    have hc := corner_original_cell_2
    exact corner_scalar_cell_contradiction (hi := (89 / 50 : ℝ)) (C := (271 / 200 : ℝ)) (Z := (453 / 10000 : ℝ))
      (r := (111 / 5000 : ℝ)) (d := (171 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell3 (hlo : (89 / 50 : ℝ) ≤ s) (hhi : s ≤ (183 / 100 : ℝ)) : False := by
    have hc := corner_original_cell_3
    exact corner_scalar_cell_contradiction (hi := (183 / 100 : ℝ)) (C := (2739 / 2000 : ℝ)) (Z := (59 / 1000 : ℝ))
      (r := (49 / 2500 : ℝ)) (d := (399 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell4 (hlo : (183 / 100 : ℝ) ≤ s) (hhi : s ≤ (19 / 10 : ℝ)) : False := by
    have hc := corner_original_cell_4
    exact corner_scalar_cell_contradiction (hi := (19 / 10 : ℝ)) (C := (13887 / 10000 : ℝ)) (Z := (813 / 10000 : ℝ))
      (r := (41 / 2500 : ℝ)) (d := (171 / 5000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  have cell5 (hlo : (19 / 10 : ℝ) ≤ s) (hhi : s ≤ (2 / 1 : ℝ)) : False := by
    have hc := corner_original_cell_5
    exact corner_scalar_cell_contradiction (hi := (2 / 1 : ℝ)) (C := (14143 / 10000 : ℝ)) (Z := (1191 / 10000 : ℝ))
      (r := (8 / 625 : ℝ)) (d := (1083 / 20000 : ℝ)) hs hhi (by norm_num) hR ha hQ hell (by norm_num)
      (by linarith only [hdelta, hlo, hell.2]) (by norm_num) (by norm_num)
      hc.1 (by norm_num) hc.2.1 hc.2.2.1 hc.2.2.2 hangular hnecessary
  by_cases h0 : s ≤ (43 / 25 : ℝ)
  · exact cell0 hslo h0
  by_cases h1 : s ≤ (87 / 50 : ℝ)
  · exact cell1 (le_of_not_ge h0) h1
  by_cases h2 : s ≤ (89 / 50 : ℝ)
  · exact cell2 (le_of_not_ge h1) h2
  by_cases h3 : s ≤ (183 / 100 : ℝ)
  · exact cell3 (le_of_not_ge h2) h3
  by_cases h4 : s ≤ (19 / 10 : ℝ)
  · exact cell4 (le_of_not_ge h3) h4
  exact cell5 (le_of_not_ge h4) (by simpa only [div_one] using hs2)

end HlawkaSchatten.AboveExponent
