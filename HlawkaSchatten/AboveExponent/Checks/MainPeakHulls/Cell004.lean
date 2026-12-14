module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakPayloads
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4Final
/-! Exact original peak cell4 hull, all3coordinates/SAMEweights; geometry not replayed. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainPeak

theorem point_identity (v : Fin 6) (j : Fin 3) :
    ((peakCellPayload004.parameters v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5] : Fin 6 → PeakParameters) v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4.vertices,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5]

theorem hull (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (7 / 10 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (19 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin peakCellPayload004.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((peakCellPayload004.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hs,ha,hb,hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4.coverage a b m h0 h1 h2 h3 h4 h5 h6
  refine ⟨w,hw,hs,?_⟩
  change ∀ j : Fin 3,(∑ v : Fin 6,w v*(((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5] : Fin 6 → PeakParameters) v).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j
  have hp (v : Fin 6) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5] : Fin 6 → PeakParameters) v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4.vertices v j := point_identity v j
  intro j
  simp_rw [hp]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell004
