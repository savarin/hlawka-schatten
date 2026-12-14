module
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientEvaluationBlock01V2
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_142 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 142) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 142 = (skeleton B thetaQ).take 141 ++
      [(skeleton B thetaQ).getD 141 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_141 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_143 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 143) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 143 = (skeleton B thetaQ).take 142 ++
      [(skeleton B thetaQ).getD 142 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_142 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_144 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 144) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 144 = (skeleton B thetaQ).take 143 ++
      [(skeleton B thetaQ).getD 143 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_143 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_145 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 145) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 145 = (skeleton B thetaQ).take 144 ++
      [(skeleton B thetaQ).getD 144 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_144 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_146 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 146) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 146 = (skeleton B thetaQ).take 145 ++
      [(skeleton B thetaQ).getD 145 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_145 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_147 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 147) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 147 = (skeleton B thetaQ).take 146 ++
      [(skeleton B thetaQ).getD 146 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_146 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_148 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 148) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 148 = (skeleton B thetaQ).take 147 ++
      [(skeleton B thetaQ).getD 147 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_147 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_149 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 149) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 149 = (skeleton B thetaQ).take 148 ++
      [(skeleton B thetaQ).getD 148 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_148 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_150 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 150) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 150 = (skeleton B thetaQ).take 149 ++
      [(skeleton B thetaQ).getD 149 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_149 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_151 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 151) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 151 = (skeleton B thetaQ).take 150 ++
      [(skeleton B thetaQ).getD 150 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_150 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_152 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 152) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 152 = (skeleton B thetaQ).take 151 ++
      [(skeleton B thetaQ).getD 151 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_151 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_153 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 153) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 153 = (skeleton B thetaQ).take 152 ++
      [(skeleton B thetaQ).getD 152 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_152 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_154 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 154) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 154 = (skeleton B thetaQ).take 153 ++
      [(skeleton B thetaQ).getD 153 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_153 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_155 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 155) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 155 = (skeleton B thetaQ).take 154 ++
      [(skeleton B thetaQ).getD 154 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_154 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_156 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 156) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 156 = (skeleton B thetaQ).take 155 ++
      [(skeleton B thetaQ).getD 155 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_155 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_157 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 157) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 157 = (skeleton B thetaQ).take 156 ++
      [(skeleton B thetaQ).getD 156 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_156 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_158 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 158) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 158 = (skeleton B thetaQ).take 157 ++
      [(skeleton B thetaQ).getD 157 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_157 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_159 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 159) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 159 = (skeleton B thetaQ).take 158 ++
      [(skeleton B thetaQ).getD 158 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_158 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_160 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 160) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 160 = (skeleton B thetaQ).take 159 ++
      [(skeleton B thetaQ).getD 159 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_159 B thetaQ p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_161 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 161) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 161 = (skeleton B thetaQ).take 160 ++
      [(skeleton B thetaQ).getD 160 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_160 B thetaQ p tau mu]
  rfl
end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
