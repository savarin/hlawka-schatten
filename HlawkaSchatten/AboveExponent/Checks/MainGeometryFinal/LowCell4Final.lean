module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part007MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part008MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part009MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4Part010MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-40931 / 3150 : ℝ) * a + (500 / 63 : ℝ) * b + (-190 / 63 : ℝ) * m + (897551 / 78750 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (6397 / 630 : ℝ) * a + (-500 / 63 : ℝ) * b + (400 / 63 : ℝ) * m + (-150337 / 15750 : ℝ)
    ·
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs28 : 0 ≤ (-2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (55073 / 13500 : ℝ)
      ·
        exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs28
      ·
        by_cases hs58 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ)
        ·
          have hq0 : 0 ≤ (12500 / 2813 : ℝ) * b + (12500 / 2813 : ℝ) * m + (-2000 / 2813 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-6250 / 2813 : ℝ) * b + (-6250 / 2813 : ℝ) * m + (-55073 / 11252 : ℝ) := by linarith
          have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-917425 / 194097 : ℝ) * b + (1182725 / 776388 : ℝ) * m + (1770401 / 388194 : ℝ) := by linarith
          have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (486175 / 194097 : ℝ) * b + (-2907725 / 776388 : ℝ) * m + (1587623 / 776388 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs60 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ)
          ·
            by_cases hs61 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ) := by linarith
              have hq3 : 0 ≤ (99981 / 11870 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-84111 / 11870 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs63 : 0 ≤ (2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-991 / 180 : ℝ)
              ·
                exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs28 hs58 hs60 hs61 hs63
              ·
                exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs28 hs58 hs60 hs61 hs63
          ·
            have hq0 : 0 ≤ (12500 / 2813 : ℝ) * b + (12500 / 2813 : ℝ) * m + (-2000 / 2813 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-6250 / 2813 : ℝ) * b + (-6250 / 2813 : ℝ) * m + (-55073 / 11252 : ℝ) := by linarith
            have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-917425 / 194097 : ℝ) * b + (1182725 / 776388 : ℝ) * m + (1770401 / 388194 : ℝ) := by linarith
            have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (486175 / 194097 : ℝ) * b + (-2907725 / 776388 : ℝ) * m + (1587623 / 776388 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs169 : 0 ≤ (-2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (55073 / 13500 : ℝ)
    ·
      by_cases hs170 : 0 ≤ (-2461 / 864 : ℝ) * a + (-575 / 108 : ℝ) * b + (25 / 27 : ℝ) * m + (70081 / 21600 : ℝ)
      ·
        by_cases hs171 : 0 ≤ (-6397 / 1440 : ℝ) * a + (125 / 36 : ℝ) * b + (-25 / 9 : ℝ) * m + (150337 / 36000 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (-2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (55073 / 13500 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2461 / 864 : ℝ) * a + (-575 / 108 : ℝ) * b + (25 / 27 : ℝ) * m + (70081 / 21600 : ℝ) := by linarith
          have hq3 : 0 ≤ (-6397 / 1440 : ℝ) * a + (125 / 36 : ℝ) * b + (-25 / 9 : ℝ) * m + (150337 / 36000 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs173 : 0 ≤ (-1039 / 80 : ℝ) * a + (-25 / 2 : ℝ) * b + (27819 / 2000 : ℝ)
          ·
            by_cases hs174 : 0 ≤ (61525 / 8592 : ℝ) * a + (14375 / 1074 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-70081 / 8592 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1039 / 80 : ℝ) * a + (-25 / 2 : ℝ) * b + (27819 / 2000 : ℝ) := by linarith
              have hq3 : 0 ≤ (61525 / 8592 : ℝ) * a + (14375 / 1074 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-70081 / 8592 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs176 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ) := by linarith
                have hq2 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ) := by linarith
                have hq3 : 0 ≤ (99981 / 11870 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-84111 / 11870 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs178 : 0 ≤ (2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-991 / 180 : ℝ)
                ·
                  exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs170 hs171 hs173 hs174 hs176 hs178
                ·
                  exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs170 hs171 hs173 hs174 hs176 hs178
          ·
            exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs170 hs171 hs173
      ·
        by_cases hs338 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ)
        ·
          exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs170 hs338
        ·
          exact coverageMemoryPart008 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs170 hs338
    ·
      by_cases hs445 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ)
      ·
        exact coverageMemoryPart009 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs445
      ·
        exact coverageMemoryPart010 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs169 hs445
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4
