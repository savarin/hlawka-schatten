/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowPayloads
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9FinalSplitV1

/-! Exact literal-point map and original guarded hull for LOW cell 9. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Every original literal point equals its SAME guarded-hull real vertex, at every coordinate. -/
theorem point_identity (v : Fin 12) (j : Fin 3) :
    ((lowCellPayload009.parameters v).point j : ℝ) = HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params9, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params10, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params11] : Fin 12 → LowParameters) v).point j : ℝ) = HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [lowCellPayload009, HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.vertices,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params0,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params1,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params2,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params3,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params4,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params5,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params6,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params7,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params8,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params9,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params10,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params11]

/-- The original guarded hull gives every coordinate of the SAME typed literal payload. -/
theorem hull (a b m : ℝ)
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
    : ∃ w : Fin lowCellPayload009.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j : Fin 3, (∑ i, w i * ((lowCellPayload009.parameters i).point j : ℝ)) =
          (![a, b, m] : Fin 3 → ℝ) j := by
  obtain ⟨w, hw, hsum, ha, hb, hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coverage a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨w, hw, hsum, ?_⟩
  change ∀ j : Fin 3, (∑ i : Fin 12, w i * (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params9, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params10, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params11] : Fin 12 → LowParameters) i).point j : ℝ)) =
    (![a, b, m] : Fin 3 → ℝ) j
  have hpoint (i : Fin 12) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params9, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params10, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params11] : Fin 12 → LowParameters) i).point j : ℝ) =
      HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.vertices i j := point_identity i j
  intro j
  simp_rw [hpoint]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm

end HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell009
