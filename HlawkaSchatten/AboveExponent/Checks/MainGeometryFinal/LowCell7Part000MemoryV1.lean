module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
set_option maxHeartbeats 0 in
theorem coverageMemoryPart000 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ))
    (hs2 : 0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-3725 / 824 : ℝ) * a + (-1250 / 309 : ℝ) * m + (13987 / 2472 : ℝ)
  ·
    have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
    have hq1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ) := by linarith
    have hq2 : 0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ) := by linarith
    have hq3 : 0 ≤ (-3725 / 824 : ℝ) * a + (-1250 / 309 : ℝ) * m + (13987 / 2472 : ℝ) := by linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-25 / 12 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 4 : ℝ)
    ·
      by_cases hs6 : 0 ≤ (-6025 / 2016 : ℝ) * a + (2575 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-7643 / 2016 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 12 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 4 : ℝ) := by linarith
        have hq3 : 0 ≤ (-6025 / 2016 : ℝ) * a + (2575 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-7643 / 2016 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs8 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ)
        ·
          have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs10 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ)
          ·
            have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs12 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ)
            ·
              have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs14 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
                have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs16 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs19 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ)
      ·
        by_cases hs20 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ) := by linarith
          have hq2 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ) := by linarith
          have hq3 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs22 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ)
          ·
            have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs24 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ)
            ·
              have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs26 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ)
              ·
                by_cases hs27 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
                  have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs29 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs32 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs35 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ)
        ·
          have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs37 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ)
          ·
            have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs39 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
              have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs41 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ) := by linarith
                have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
