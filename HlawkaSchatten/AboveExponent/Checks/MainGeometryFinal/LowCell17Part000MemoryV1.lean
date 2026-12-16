module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
set_option maxHeartbeats 0 in
theorem coverageMemoryPart000 (a b m : ℝ)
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
    (hs2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)
  ·
    have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
    have hq1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ) := by linarith
    have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ) := by linarith
    have hq3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ)
    ·
      by_cases hs6 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
      ·
        have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
        have hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ) := by linarith
        have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs8 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs10 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs12 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs14 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs16 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs18 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs20 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs23 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
      ·
        by_cases hs24 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
        ·
          have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
          have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs26 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs28 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs30 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ)
              ·
                by_cases hs31 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs33 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs35 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs37 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs40 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs42 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs44 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs47 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs49 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs51 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
              have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs53 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs55 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs57 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
