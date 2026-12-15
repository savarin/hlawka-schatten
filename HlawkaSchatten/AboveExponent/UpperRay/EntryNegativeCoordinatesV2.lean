module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryNegativeElimination

/-! Coordinate bounds underlying the exact original equation12 mass reduction. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem entry_negative_coordinate_bounds {x N k n a u B delta : ℝ}
    (hx : 0 < x) (hN : 0 ≤ N) (hNk : N ≤ k) (hn : 0 ≤ n) (hn1 : n ≤ 1)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hB : 1 ≤ B) (hd : 0 ≤ delta)
    (hdelta : delta = n * a / B - u * k) :
    0 ≤ (a - u * N) / (x + N) ∧
      B * delta / (x + k) ≤ (a - u * N) / (x + N) ∧
      delta / (1 + n) ≤ ((a - u * N) / (x + N)) * ((x + N) / 2) / B := by
  have hBp : 0 < B := by linarith only [hB]
  have hk : 0 ≤ k := hN.trans hNk
  have hY : 0 < x + k := by linarith only [hx, hk]
  have hYN : 0 < x + N := by linarith only [hx, hN]
  have hZ : 0 < 1 + n := by linarith only [hn]
  have he : B * delta = n * a - u * k * B := by
    rw [hdelta]
    field_simp [hBp.ne'] <;> ring
  have hna := mul_le_mul_of_nonneg_right hn1 ha
  have huN := mul_le_mul_of_nonneg_left hNk hu
  have hukB := mul_le_mul_of_nonneg_left hB (mul_nonneg hu hk)
  have hdB := mul_nonneg hBp.le hd
  have hnum : 0 ≤ a - u * N := by nlinarith only [he, hna, huN, hukB, hdB]
  refine ⟨div_nonneg hnum hYN.le, ?_, ?_⟩
  · have hfirst : B * delta ≤ n * a - u * k := by nlinarith only [he, hukB]
    have h1 := div_le_div_of_nonneg_right hfirst hY.le
    have h2 := entry_negative_other_mass_antitone hx hN hNk hn ha hu
    have h3 : (n * a - u * N) / (x + N) ≤ (a - u * N) / (x + N) := by
      apply div_le_div_of_nonneg_right _ hYN.le
      linarith only [hna]
    exact h1.trans (h2.trans h3)
  · have hnum0 : delta ≤ n * (a / B) - u * N := by
      calc
        delta = n * (a / B) - u * k := by rw [hdelta]; ring
        _ ≤ n * (a / B) - u * N := sub_le_sub_left huN _
    have h1 := div_le_div_of_nonneg_right hnum0 hZ.le
    have h2 := entry_negative_input_monotone hn hn1 (div_nonneg ha hBp.le) (mul_nonneg hu hN)
    have h3 : (a / B - u * N) / 2 ≤ (a - u * N) / (2 * B) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hBp)).mpr
      have heq : ((a / B - u * N) / 2) * (2 * B) = a - u * N * B := by
        field_simp [hBp.ne'] <;> ring
      rw [heq]
      have hmult := mul_le_mul_of_nonneg_left hB (mul_nonneg hu hN)
      nlinarith only [hmult]
    have heq : (a - u * N) / (2 * B) = ((a - u * N) / (x + N)) * ((x + N) / 2) / B := by
      field_simp [hYN.ne', hBp.ne'] <;> ring
    rw [← heq]
    exact h1.trans (h2.trans h3)

end HlawkaSchatten.AboveExponent.UpperRay
