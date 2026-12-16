module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11HelpersMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
set_option maxHeartbeats 0 in
theorem coverageMemoryPart000 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ))
    (hs2 : 0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-427750 / 186169 : ℝ) * a + (-5000 / 2243 : ℝ) * m + (447550 / 186169 : ℝ)
  ·
    have hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ) := by linarith
    have hq1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ) := by linarith
    have hq2 : 0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ) := by linarith
    have hq3 : 0 ≤ (-427750 / 186169 : ℝ) * a + (-5000 / 2243 : ℝ) * m + (447550 / 186169 : ℝ) := by linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
    have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
    have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
    exact tetra9 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
