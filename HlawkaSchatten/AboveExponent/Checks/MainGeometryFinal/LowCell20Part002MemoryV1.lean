module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20
set_option maxHeartbeats 0 in
theorem coverageMemoryPart002 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (13 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs149 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ)
  ·
    by_cases hs150 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)
    ·
      by_cases hs151 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
      ·
        have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
        have hq2 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ) := by linarith
        have hq3 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
        exact tetra1 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs153 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs155 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
          ·
            by_cases hs156 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
            ·
              by_cases hs157 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
                have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs159 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs162 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
            have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
      have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
      exact tetra9 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs167 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
    ·
      by_cases hs168 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ)
      ·
        have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
        have hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ) := by linarith
        have hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ) := by linarith
        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs170 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
        ·
          have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
          have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs173 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
      ·
        have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
        have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs175 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ)
        ·
          have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
          have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs177 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
            have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20
