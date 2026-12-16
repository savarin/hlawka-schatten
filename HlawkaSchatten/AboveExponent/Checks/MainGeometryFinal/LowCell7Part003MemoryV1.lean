module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
set_option maxHeartbeats 0 in
theorem coverageMemoryPart003 (a b m : ℝ)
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
    (hs1 : ¬ (0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs173 : 0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ)
  ·
    by_cases hs174 : 0 ≤ (-25 / 12 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 4 : ℝ)
    ·
      by_cases hs175 : 0 ≤ (-6025 / 2016 : ℝ) * a + (2575 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-7643 / 2016 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 12 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 4 : ℝ) := by linarith
        have hq3 : 0 ≤ (-6025 / 2016 : ℝ) * a + (2575 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-7643 / 2016 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs177 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ)
        ·
          by_cases hs178 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ) := by linarith
            have hq2 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ) := by linarith
            have hq3 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs181 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ)
          ·
            by_cases hs182 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ)
            ·
              by_cases hs183 : 0 ≤ (-1065 / 224 : ℝ) * a + (233 / 28 : ℝ) * b + (-25 / 2 : ℝ) * m + (489 / 224 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ) := by linarith
                have hq2 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1065 / 224 : ℝ) * a + (233 / 28 : ℝ) * b + (-25 / 2 : ℝ) * m + (489 / 224 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs185 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ)
                ·
                  by_cases hs186 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
                  have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs190 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ) := by linarith
                have hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs193 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ) := by linarith
              have hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
              have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
      have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
      exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs197 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ)
    ·
      by_cases hs198 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ)
      ·
        by_cases hs199 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ) := by linarith
          have hq2 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ) := by linarith
          have hq3 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs202 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ) := by linarith
          have hq2 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1065 / 224 : ℝ) * a + (233 / 28 : ℝ) * b + (-25 / 2 : ℝ) * m + (489 / 224 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by linarith
          have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by linarith
          have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by linarith
          have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs205 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
        have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs207 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ) := by linarith
          have hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs209 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ) := by linarith
            have hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ) := by linarith
            have hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ) := by linarith
            have hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ) := by linarith
            have hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
