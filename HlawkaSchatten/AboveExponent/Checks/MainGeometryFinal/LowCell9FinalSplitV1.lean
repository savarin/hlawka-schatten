module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9HelpersSplitV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part000MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part001MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part002MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part003MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part004MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part005MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part006MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part007MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part008MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part009MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part010MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part011MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part012MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part013MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part014MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part015MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part016MemoryV1
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9Part017MemoryV1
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
      exact coverageMemoryPart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs58 : 0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)
      ·
        exact coverageMemoryPart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs58
      ·
        by_cases hs80 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
        ·
          by_cases hs81 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)
          ·
            have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by linarith
            have hq1 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ) := by linarith
            have hq3 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs83 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)
            ·
              exact coverageMemoryPart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs58 hs80 hs81 hs83
            ·
              exact coverageMemoryPart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs58 hs80 hs81 hs83
        ·
          exact coverageMemoryPart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs58 hs80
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
              by_cases hs256 : 0 ≤ (188075 / 120528 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-164603 / 120528 : ℝ)
              ·
                have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by linarith
                have hq1 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ) := by linarith
                have hq2 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ) := by linarith
                have hq3 : 0 ≤ (188075 / 120528 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-164603 / 120528 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs258 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ)
                ·
                  by_cases hs259 : 0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by linarith
                    have hq1 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ) := by linarith
                    have hq2 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs261 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ)
                    ·
                      exact coverageMemoryPart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255 hs256 hs258 hs259 hs261
                    ·
                      by_cases hs307 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ)
                      ·
                        exact coverageMemoryPart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255 hs256 hs258 hs259 hs261 hs307
                      ·
                        exact coverageMemoryPart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255 hs256 hs258 hs259 hs261 hs307
                ·
                  have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              exact coverageMemoryPart008 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255
      ·
        by_cases hs508 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
        ·
          exact coverageMemoryPart009 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508
        ·
          by_cases hs530 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ)
          ·
            exact coverageMemoryPart010 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530
          ·
            exact coverageMemoryPart011 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530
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
            by_cases hs637 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ)
            ·
              have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by linarith
              have hq1 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ) := by linarith
              have hq2 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ) := by linarith
              have hq3 : 0 ≤ (188075 / 120528 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-164603 / 120528 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs639 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)
              ·
                exact coverageMemoryPart012 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636 hs637 hs639
              ·
                exact coverageMemoryPart013 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636 hs637 hs639
          ·
            by_cases hs740 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)
            ·
              exact coverageMemoryPart014 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636 hs740
            ·
              exact coverageMemoryPart015 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636 hs740
      ·
        by_cases hs841 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)
        ·
          exact coverageMemoryPart016 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs841
        ·
          exact coverageMemoryPart017 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs841
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
