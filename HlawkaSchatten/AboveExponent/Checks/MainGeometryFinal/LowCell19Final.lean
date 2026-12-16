module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part007MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19Part008MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (148412 / 4641 : ℝ) * a + (-1000 / 273 : ℝ) * b + (110200 / 4641 : ℝ) * m + (-329713 / 7735 : ℝ)
    ·
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
  ·
    by_cases hs155 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)
    ·
      by_cases hs156 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
      ·
        by_cases hs157 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ)
        ·
          have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ) := by linarith
          have hq2 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ) := by linarith
          have hq3 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs159 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
          ·
            exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159
          ·
            exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159
      ·
        exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156
    ·
      by_cases hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
      ·
        by_cases hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
        ·
          by_cases hs393 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)
          ·
            have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ) := by linarith
            have hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs395 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
              have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs397 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
              ·
                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                ·
                  exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399
                ·
                  exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399
        ·
          exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392
      ·
        exact coverageMemoryPart008 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
