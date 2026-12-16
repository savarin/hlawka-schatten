module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part007MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part008MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part009MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part010MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11Part011MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ)
    ·
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs6 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ) := by linarith
          have hq1 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ) := by linarith
          have hq3 : 0 ≤ (-33045 / 90304 : ℝ) * a + (11215 / 1632 : ℝ) * b + (-125 / 48 : ℝ) * m + (-733003 / 270912 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
          ·
            by_cases hs10 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)
            ·
              exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs7 hs9 hs10
            ·
              exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs7 hs9 hs10
          ·
            exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs7 hs9
      ·
        by_cases hs166 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
        ·
          by_cases hs167 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)
          ·
            exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs166 hs167
          ·
            by_cases hs193 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
            ·
              exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs166 hs167 hs193
            ·
              exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs166 hs167 hs193
        ·
          exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs6 hs166
  ·
    by_cases hs323 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ)
    ·
      exact coverageMemoryPart008 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs323
    ·
      by_cases hs407 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
      ·
        by_cases hs408 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)
        ·
          exact coverageMemoryPart009 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs323 hs407 hs408
        ·
          exact coverageMemoryPart010 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs323 hs407 hs408
      ·
        exact coverageMemoryPart011 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs323 hs407
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
