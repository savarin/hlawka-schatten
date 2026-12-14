module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9HelpersSplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part000SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part001SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part002SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part003SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part004SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part005SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part006SplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part007SplitV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (302275 / 17919 : ℝ) * a + (-2500 / 543 : ℝ) * b + (10000 / 543 : ℝ) * m + (-104455 / 5973 : ℝ)
    ·
      exact coveragePart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      exact coveragePart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
  ·
    by_cases hs249 : 0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)
    ·
      by_cases hs250 : 0 ≤ (-1453 / 792 : ℝ) * a + (-25 / 6 : ℝ) * b + (2773 / 1320 : ℝ)
      ·
        by_cases hs251 : 0 ≤ (-12091 / 3960 : ℝ) * a + (5 / 6 : ℝ) * b + (-10 / 3 : ℝ) * m + (20891 / 6600 : ℝ)
        ·
          have hq0 : 0 ≤ (50 / 11 : ℝ) * a + (-30 / 11 : ℝ) := by linarith
          have hq1 : 0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ) := by linarith
          have hq2 : 0 ≤ (-1453 / 792 : ℝ) * a + (-25 / 6 : ℝ) * b + (2773 / 1320 : ℝ) := by linarith
          have hq3 : 0 ≤ (-12091 / 3960 : ℝ) * a + (5 / 6 : ℝ) * b + (-10 / 3 : ℝ) * m + (20891 / 6600 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs253 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
          ·
            have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by linarith
            have hq1 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ) := by linarith
            have hq3 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs255 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)
            ·
              exact coveragePart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255
            ·
              exact coveragePart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255
      ·
        exact coveragePart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250
    ·
      by_cases hs633 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
      ·
        by_cases hs634 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)
        ·
          have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by linarith
          have hq1 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ) := by linarith
          have hq3 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs636 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)
          ·
            exact coveragePart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636
          ·
            exact coveragePart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636
      ·
        exact coveragePart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
