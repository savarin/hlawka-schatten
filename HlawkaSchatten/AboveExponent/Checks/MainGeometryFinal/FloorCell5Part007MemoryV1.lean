module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
set_option maxHeartbeats 0 in
theorem coverageMemoryPart007 (a b m : ℝ)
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
    (hs1 : ¬ (0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ)))
    (hs217 : ¬ (0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)))
    (hs437 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ))
    (hs438 : ¬ (0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs538 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
  ·
    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
    exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs540 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
    ·
      have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
      have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
      have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
      have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs542 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
      ·
        by_cases hs543 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
          have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
          have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs545 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
            have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs547 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
            ·
              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs549 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
              ·
                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs551 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                ·
                  by_cases hs552 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                    have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs554 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs556 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs559 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs561 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs563 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                      ·
                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs566 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
        ·
          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
          have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs568 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
          ·
            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
            have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs570 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
            ·
              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs572 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
              ·
                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs574 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                ·
                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs576 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
