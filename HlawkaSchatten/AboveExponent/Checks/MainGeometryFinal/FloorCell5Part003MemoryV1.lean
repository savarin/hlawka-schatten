module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
set_option maxHeartbeats 0 in
theorem coverageMemoryPart003 (a b m : ℝ)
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
    (hs217 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ))
    (hs218 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ))
    (hs219 : ¬ (0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs221 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
  ·
    by_cases hs222 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ)
    ·
      have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
      have hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ) := by linarith
      have hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ) := by linarith
      have hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ) := by linarith
      exact tetra2 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs224 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
      ·
        have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
        have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs226 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
        ·
          have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
          have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs228 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
          ·
            by_cases hs229 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
            ·
              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs231 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
              ·
                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs233 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs235 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                  ·
                    by_cases hs236 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                      have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs238 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                        have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs240 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs242 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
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
                    by_cases hs245 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                      have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs247 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                      ·
                        by_cases hs248 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs250 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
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
                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
            have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs255 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
    ·
      have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
      have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
      exact tetra11 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs257 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
      ·
        by_cases hs258 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
          have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
          have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs260 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
          ·
            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
            have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs262 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
            ·
              by_cases hs263 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
              ·
                have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs265 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                ·
                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs267 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                    have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs269 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                      have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs271 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs273 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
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
              by_cases hs276 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
              ·
                by_cases hs277 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                ·
                  by_cases hs278 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs280 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                      have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs282 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                        have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs284 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs286 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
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
                  by_cases hs289 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                    have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs291 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                      have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs293 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs295 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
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
                by_cases hs298 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                ·
                  have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                  have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs300 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                    have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs302 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs305 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
        ·
          have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
          have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs307 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
          ·
            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
            have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
            exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs309 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
            ·
              have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
              have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs311 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
              ·
                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs313 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                ·
                  have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                  have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs315 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs317 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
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
