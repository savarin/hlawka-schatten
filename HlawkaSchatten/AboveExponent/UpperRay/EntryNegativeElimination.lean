module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryPowerSegments

/-! Exact elimination and quotient monotonicity in the original negative-entry equation12. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem entry_negative_affine_eliminate {q a w c tx : ℝ} (htx : 0 ≤ tx)
    (h0 : q ≤ a - w) (h1 : q ≤ tx * w - c) : q ≤ (tx * a - c) / (1 + tx) := by
  have h := mul_le_mul_of_nonneg_left h0 htx
  apply (le_div_iff₀ (show 0 < 1 + tx by linarith only [htx])).mpr
  nlinarith only [h, h1]

theorem entry_negative_normalized_eliminate {P q a w c tx : ℝ} (hP : 0 < P) (htx : 0 ≤ tx)
    (h0 : P * q ≤ a - w) (h1 : P * q ≤ tx * w - c) :
    q ≤ (tx * a - c) / ((1 + tx) * P) := by
  have hden : 0 < 1 + tx := by linarith only [htx]
  have h := (le_div_iff₀ hden).mp (entry_negative_affine_eliminate htx h0 h1)
  apply (le_div_iff₀ (mul_pos hden hP)).mpr
  nlinarith only [h]

theorem entry_negative_input_monotone {n a c : ℝ} (hn : 0 ≤ n) (hn1 : n ≤ 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : (n * a - c) / (1 + n) ≤ (a - c) / 2 := by
  apply (div_le_div_iff₀ (by linarith only [hn] : 0 < 1 + n) (by norm_num : (0 : ℝ) < 2)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hn1) (add_nonneg ha hc)
  nlinarith only [h]

theorem entry_negative_other_mass_antitone {x N k n a u : ℝ}
    (hx : 0 < x) (hN : 0 ≤ N) (hNk : N ≤ k) (hn : 0 ≤ n) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    (n * a - u * k) / (x + k) ≤ (n * a - u * N) / (x + N) := by
  have hk : 0 ≤ k := hN.trans hNk
  apply (div_le_div_iff₀ (by linarith only [hx, hk] : 0 < x + k)
    (by linarith only [hx, hN] : 0 < x + N)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hNk)
    (add_nonneg (mul_nonneg hn ha) (mul_nonneg hu hx.le))
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
