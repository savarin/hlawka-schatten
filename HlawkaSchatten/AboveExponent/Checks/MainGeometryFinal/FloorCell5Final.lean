module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part007MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5Part008MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-12 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (-124893 / 8750 : ℝ)
    ·
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2
    ·
      by_cases hs54 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)
      ·
        exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54
      ·
        exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs2 hs54
  ·
    by_cases hs217 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)
    ·
      by_cases hs218 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ)
      ·
        by_cases hs219 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ) := by linarith
          have hq2 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ) := by linarith
          have hq3 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs219
      ·
        by_cases hs320 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
        ·
          exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs320
        ·
          exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs218 hs320
    ·
      by_cases hs437 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
      ·
        by_cases hs438 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
        ·
          exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438
        ·
          exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437 hs438
      ·
        exact coverageMemoryPart008 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs1 hs217 hs437
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
