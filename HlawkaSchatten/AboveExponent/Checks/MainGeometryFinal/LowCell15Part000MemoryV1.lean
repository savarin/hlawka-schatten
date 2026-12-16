module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
set_option maxHeartbeats 0 in
theorem coverageMemoryPart000 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs2 : 0 ≤ (419000 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10400 / 1197 : ℝ)
  ·
    by_cases hs3 : 0 ≤ (-1775 / 171 : ℝ) * a + (-25 / 3 : ℝ) * m + (1736 / 171 : ℝ)
    ·
      have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
      have hq1 : 0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ) := by linarith
      have hq2 : 0 ≤ (419000 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10400 / 1197 : ℝ) := by linarith
      have hq3 : 0 ≤ (-1775 / 171 : ℝ) * a + (-25 / 3 : ℝ) * m + (1736 / 171 : ℝ) := by linarith
      exact tetra0 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs5 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ)
      ·
        have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
        have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
        have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
        have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
        exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs7 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
        ·
          by_cases hs8 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
            have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
            have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs10 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
              have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs12 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                ·
                  by_cases hs15 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
          have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs20 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ)
    ·
      by_cases hs21 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ)
      ·
        have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
        have hq1 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ) := by linarith
        have hq2 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ) := by linarith
        have hq3 : 0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs23 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
        ·
          by_cases hs24 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
            have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
            have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs26 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
              have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
              have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs28 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
              ·
                by_cases hs29 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                  have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                  have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs31 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                  have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs37 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
          ·
            by_cases hs38 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
              have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
              have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs40 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs42 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                ·
                  by_cases hs43 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs45 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs50 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
      ·
        have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
        have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
        have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
        have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
        exact tetra12 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs52 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
        ·
          by_cases hs53 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
          ·
            have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
            have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
            have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
            have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs55 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
            ·
              have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
              have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs57 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
              ·
                by_cases hs58 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                  have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs60 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs62 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs65 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs67 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                    have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs70 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
          ·
            have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
            have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
            have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
            have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs72 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
            ·
              have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
              have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs74 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs76 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs78 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                    have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                    have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
