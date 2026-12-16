module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16Part003MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ)
  ·
    exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1
  ·
    by_cases hs55 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ)
    ·
      by_cases hs56 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ)
      ·
        exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs55 hs56
      ·
        exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs55 hs56
    ·
      exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs55
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
