module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10Part007MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ)
    ·
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs82 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)
      ·
        exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs82
      ·
        by_cases hs118 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
          have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
          have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
          have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs120 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
          ·
            exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs82 hs118 hs120
          ·
            exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs82 hs118 hs120
  ·
    by_cases hs239 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)
    ·
      by_cases hs240 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)
      ·
        exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs239 hs240
      ·
        exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs239 hs240
    ·
      by_cases hs397 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
      ·
        exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs239 hs397
      ·
        exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs239 hs397
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
