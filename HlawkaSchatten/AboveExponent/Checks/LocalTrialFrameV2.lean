module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialEvaluationBlock13
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialMathematicsV2
public import HlawkaSchatten.AboveExponent.Checks.GraphBoundsTakeV2
/-! Same literal local graph, all three original prefix modes; no uniform-exponent inequality assumed. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def actualBounds (nodes : List Node) (i : Fin 257) : RatBounds := boundsAt nodes i

def localTemplateCheck (mode : Mode) (nodes : List Node) (P : Parameters) : Bool :=
  templateCheck (nodes.take mode.size) ((skeleton (actualBounds nodes) P).take mode.size)

theorem local_values_enclosed (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take mode.size)
      ((values (actualBounds nodes) P).take mode.size) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound (List.Forall₂.nil : List.Forall₂ Contains [] []) hcheck
  have hp : evalGraph [] (nodes.take mode.size) = some ((values (actualBounds nodes) P).take mode.size) :=
    (templateCheck_sound hshape []).trans (eval_mode mode (actualBounds nodes) P)
  exact prefix_containment mode.size (by cases mode <;> rfl) hp heval hrel

theorem bound_4 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 4 < mode.size) :
    Contains (boundsAt nodes 4) ((3:ℝ)^(1/(P.E:ℝ))) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 4 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 4 0 =
      v4 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 4 hindex, model_4] at hb
  exact hb

theorem bound_7 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 7 < mode.size) :
    Contains (boundsAt nodes 7) (gammaLo (actualBounds nodes)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 7 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 7 0 =
      v7 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 7 hindex, model_7] at hb
  exact hb

theorem bound_12 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 12 < mode.size) :
    Contains (boundsAt nodes 12) ((3:ℝ)^(1/(P.e:ℝ))) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 12 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 12 0 =
      v12 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 12 hindex, model_12] at hb
  exact hb

theorem bound_15 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 15 < mode.size) :
    Contains (boundsAt nodes 15) (gammaHi (actualBounds nodes)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 15 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 15 0 =
      v15 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 15 hindex, model_15] at hb
  exact hb

theorem bound_26 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 26 < mode.size) :
    Contains (boundsAt nodes 26) (trialNorm 2 1 (P.A:ℝ) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 26 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 26 0 =
      v26 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 26 hindex, model_26] at hb
  exact hb

theorem bound_38 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 38 < mode.size) :
    Contains (boundsAt nodes 38) (trialNorm 2 1 (P.A:ℝ) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 38 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 38 0 =
      v38 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 38 hindex, model_38] at hb
  exact hb

theorem bound_53 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 53 < mode.size) :
    Contains (boundsAt nodes 53) (trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 53 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 53 0 =
      v53 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 53 hindex, model_53] at hb
  exact hb

theorem bound_68 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 68 < mode.size) :
    Contains (boundsAt nodes 68) (trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 68 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 68 0 =
      v68 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 68 hindex, model_68] at hb
  exact hb

theorem bound_79 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 79 < mode.size) :
    Contains (boundsAt nodes 79) (((P.A:ℝ)/hi (actualBounds nodes) 38)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 79 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 79 0 =
      v79 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 79 hindex, model_79] at hb
  exact hb

theorem bound_90 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 90 < mode.size) :
    Contains (boundsAt nodes 90) (((P.A:ℝ)/lo (actualBounds nodes) 26)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 90 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 90 0 =
      v90 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 90 hindex, model_90] at hb
  exact hb

theorem bound_101 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 101 < mode.size) :
    Contains (boundsAt nodes 101) ((((1-(P.A:ℝ))/2)/hi (actualBounds nodes) 68)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 101 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 101 0 =
      v101 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 101 hindex, model_101] at hb
  exact hb

theorem bound_112 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 112 < mode.size) :
    Contains (boundsAt nodes 112) ((((1-(P.A:ℝ))/2)/lo (actualBounds nodes) 53)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 112 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 112 0 =
      v112 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 112 hindex, model_112] at hb
  exact hb

theorem bound_131 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 131 < mode.size) :
    Contains (boundsAt nodes 131) (lowerLine (actualBounds nodes) P) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 131 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 131 0 =
      v131 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 131 hindex, model_131] at hb
  exact hb

theorem bound_139 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 139 < mode.size) :
    Contains (boundsAt nodes 139) (leftSlope (actualBounds nodes) P) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 139 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 139 0 =
      v139 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 139 hindex, model_139] at hb
  exact hb

theorem bound_150 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 150 < mode.size) :
    Contains (boundsAt nodes 150) (upperValue (actualBounds nodes) P) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 150 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 150 0 =
      v150 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 150 hindex, model_150] at hb
  exact hb

theorem bound_161 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 161 < mode.size) :
    Contains (boundsAt nodes 161) (trialNorm 2 1 (P.B:ℝ) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 161 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 161 0 =
      v161 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 161 hindex, model_161] at hb
  exact hb

theorem bound_173 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 173 < mode.size) :
    Contains (boundsAt nodes 173) (trialNorm 2 1 (P.B:ℝ) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 173 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 173 0 =
      v173 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 173 hindex, model_173] at hb
  exact hb

theorem bound_188 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 188 < mode.size) :
    Contains (boundsAt nodes 188) (trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 188 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 188 0 =
      v188 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 188 hindex, model_188] at hb
  exact hb

theorem bound_203 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 203 < mode.size) :
    Contains (boundsAt nodes 203) (trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 203 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 203 0 =
      v203 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 203 hindex, model_203] at hb
  exact hb

theorem bound_214 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 214 < mode.size) :
    Contains (boundsAt nodes 214) (((P.B:ℝ)/hi (actualBounds nodes) 173)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 214 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 214 0 =
      v214 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 214 hindex, model_214] at hb
  exact hb

theorem bound_225 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 225 < mode.size) :
    Contains (boundsAt nodes 225) (((P.B:ℝ)/lo (actualBounds nodes) 161)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 225 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 225 0 =
      v225 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 225 hindex, model_225] at hb
  exact hb

theorem bound_236 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 236 < mode.size) :
    Contains (boundsAt nodes 236) ((((1-(P.B:ℝ))/2)/hi (actualBounds nodes) 203)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 236 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 236 0 =
      v236 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 236 hindex, model_236] at hb
  exact hb

theorem bound_247 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 247 < mode.size) :
    Contains (boundsAt nodes 247) ((((1-(P.B:ℝ))/2)/lo (actualBounds nodes) 188)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 247 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 247 0 =
      v247 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 247 hindex, model_247] at hb
  exact hb

theorem bound_256 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 256 < mode.size) :
    Contains (boundsAt nodes 256) (rightSlope (actualBounds nodes) P) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 256 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 256 0 =
      v256 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 256 hindex, model_256] at hb
  exact hb

end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
