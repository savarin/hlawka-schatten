module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13
set_option maxHeartbeats 0 in
theorem coverageMemoryPart001 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ)))
    (hs97 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs98 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
  ·
    by_cases hs99 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ)
    ·
      have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
      have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by linarith
      have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by linarith
      have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by linarith
      exact tetra1 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs101 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
      ·
        by_cases hs102 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ)
        ·
          have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
          have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
          have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
          have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs104 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
            have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs106 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
            ·
              by_cases hs107 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs109 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                  have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
              have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
              have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
              have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs113 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
        ·
          by_cases hs114 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
            have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs116 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
              have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs119 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
            have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
            have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs122 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
    ·
      by_cases hs123 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
      ·
        have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
        have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
        have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
        have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs125 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
        ·
          by_cases hs126 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs128 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
              have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
              have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs131 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
            have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
            have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
            have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs134 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
      ·
        have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
        have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
        have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
        have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs136 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
        ·
          have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
          have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
          have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
          have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13
