module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1HelpersMemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part007MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part008MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part009MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part010MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1Part011MemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)
    ·
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs48 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)
      ·
        exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs48
      ·
        by_cases hs74 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)
        ·
          have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by linarith
          have hq1 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ) := by linarith
          have hq2 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ) := by linarith
          have hq3 : 0 ≤ (-47290 / 11493 : ℝ) * a + (10175 / 11493 : ℝ) * b + (-7250 / 3831 : ℝ) * m + (190478 / 57465 : ℝ) := by linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs76 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ)
          ·
            by_cases hs77 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)
            ·
              have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ) := by linarith
              have hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ) := by linarith
              have hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs79 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ)
              ·
                exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs48 hs74 hs76 hs77 hs79
              ·
                exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs48 hs74 hs76 hs77 hs79
          ·
            have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by linarith
            have hq1 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ) := by linarith
            have hq2 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ) := by linarith
            have hq3 : 0 ≤ (-47290 / 11493 : ℝ) * a + (10175 / 11493 : ℝ) * b + (-7250 / 3831 : ℝ) * m + (190478 / 57465 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs187 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)
    ·
      by_cases hs188 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ)
      ·
        by_cases hs189 : 0 ≤ (-5123 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (434747 / 135000 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ) := by linarith
          have hq3 : 0 ≤ (-5123 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (434747 / 135000 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs191 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ)
          ·
            by_cases hs192 : 0 ≤ (87088 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1910908 / 28275 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ) := by linarith
              have hq2 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ) := by linarith
              have hq3 : 0 ≤ (87088 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1910908 / 28275 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs194 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ) := by linarith
                have hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs196 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ)
                ·
                  exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs188 hs189 hs191 hs192 hs194 hs196
                ·
                  exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs188 hs189 hs191 hs192 hs194 hs196
          ·
            exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs188 hs189 hs191
      ·
        by_cases hs330 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)
        ·
          exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs188 hs330
        ·
          exact coverageMemoryPart008 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs188 hs330
    ·
      by_cases hs441 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)
      ·
        exact coverageMemoryPart009 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs441
      ·
        by_cases hs483 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ)
        ·
          exact coverageMemoryPart010 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs441 hs483
        ·
          exact coverageMemoryPart011 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs187 hs441 hs483
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
