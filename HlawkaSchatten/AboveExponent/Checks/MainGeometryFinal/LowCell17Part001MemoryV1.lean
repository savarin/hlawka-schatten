module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
set_option maxHeartbeats 0 in
theorem coverageMemoryPart001 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (8 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ))
    (hs2 : ¬ (0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs60 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ)
  ·
    by_cases hs61 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ)
    ·
      have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
      have hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
      have hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ) := by linarith
      have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
      exact tetra1 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs63 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
      ·
        by_cases hs64 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ)
        ·
          by_cases hs65 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
            have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs67 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs71 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
                ·
                  by_cases hs72 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ)
                  ·
                    by_cases hs73 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs75 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs77 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                        ·
                          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs79 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs82 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs84 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                      ·
                        by_cases hs85 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)
                        ·
                          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs87 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                          ·
                            by_cases hs88 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs92 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                        ·
                          by_cases hs93 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs97 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs99 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs101 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                      ·
                        by_cases hs102 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs107 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
        ·
          by_cases hs108 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
            have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs110 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs112 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs114 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs116 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs118 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs122 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
    ·
      by_cases hs123 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ)
      ·
        have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
        have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
        have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs125 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
        ·
          by_cases hs126 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
            have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
            have hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs129 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
          ·
            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs131 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
              have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs133 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ)
              ·
                by_cases hs134 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs138 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
      ·
        have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
        have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
        have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs140 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
        ·
          have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs142 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
            have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs144 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ)
            ·
              by_cases hs145 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                have hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
