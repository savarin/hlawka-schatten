module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakPayloads
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2Final
/-! Exact original peak cell2 hull, all3coordinates/SAMEweights; geometry not replayed. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak

theorem point_identity (v : Fin 8) (j : Fin 3) :
    ((peakCellPayload002.parameters v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params7] : Fin 8 → PeakParameters) v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2.vertices,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params0,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params1,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params2,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params3,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params4,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params5,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params6,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params7]

theorem hull (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (19 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin peakCellPayload002.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((peakCellPayload002.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hs,ha,hb,hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2.coverage a b m h0 h1 h2 h3 h4 h5 h6
  refine ⟨w,hw,hs,?_⟩
  change ∀ j : Fin 3,(∑ v : Fin 8,w v*(((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params7] : Fin 8 → PeakParameters) v).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j
  have hp (v : Fin 8) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params7] : Fin 8 → PeakParameters) v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2.vertices v j := point_identity v j
  intro j
  simp_rw [hp]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell002
