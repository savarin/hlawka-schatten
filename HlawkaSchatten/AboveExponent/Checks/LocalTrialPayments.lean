module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialUniformFrame
/-! Literal signed local-trial tests imply uniform actual trial inequalities on the same closed p interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph LocalTrialEnclosures NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
structure ParameterBounds (P : Parameters) : Prop where
  e_lower : 1 ≤ (P.e:ℝ)
  A_lower : 0 ≤ (P.A:ℝ)
  AB : (P.A:ℝ) < (P.B:ℝ)
  B_upper : (P.B:ℝ) ≤ 1
  l_lower : 0 < (P.l:ℝ)
  lu : (P.l:ℝ) ≤ (P.u:ℝ)
  u_upper : (P.u:ℝ) ≤ 1

def parameterCheck (P : Parameters) : Bool :=
  decide (1 ≤ P.e ∧ 0 ≤ P.A ∧ P.A < P.B ∧ P.B ≤ 1 ∧ 0 < P.l ∧ P.l ≤ P.u ∧ P.u ≤ 1)

theorem parameterCheck_sound (P : Parameters) (h : parameterCheck P = true) : ParameterBounds P := by
  have hr := of_decide_eq_true h
  rcases hr with ⟨he,hA,hAB,hB,hl,hlu,hu⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast he
  · exact_mod_cast hA
  · exact_mod_cast hAB
  · exact_mod_cast hB
  · exact_mod_cast hl
  · exact_mod_cast hlu
  · exact_mod_cast hu

noncomputable def lowerActual (P : Parameters) (p : ℝ) : ℝ :=
  (2-(P.l:ℝ))*(trialM P.A p+trialX P.A p*((P.B:ℝ)-(P.A:ℝ)))+
    (P.l:ℝ)*trialGamma p*(2-(P.B:ℝ))-2*trialN P.A p
noncomputable def leftActual (P : Parameters) (p : ℝ) : ℝ :=
  (P.l:ℝ)*trialGamma p-(2-(P.l:ℝ))*trialX P.A p-2*trialY P.A p
noncomputable def upperActual (P : Parameters) (p : ℝ) : ℝ :=
  2*trialN P.A p-(2-(P.u:ℝ))*trialM P.A p-(P.u:ℝ)*trialGamma p*(2-(P.A:ℝ))
noncomputable def rightActual (P : Parameters) (p : ℝ) : ℝ :=
  (2-(P.u:ℝ))*trialX P.B p+2*trialY P.B p-(P.u:ℝ)*trialGamma p

theorem lower_paid (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    (hP : ParameterBounds P) {p : ℝ} (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (hML0 : 0 < lo (actualBounds nodes) 26) (hNL0 : 0 < lo (actualBounds nodes) 53)
    (hfinite : (0:ℚ) < (boundsAt nodes 131).lo) : 0 < lowerActual P p := by
  have he0 : 0 < (P.e:ℝ) := lt_of_lt_of_le (by norm_num) hP.e_lower
  have hg := gamma_bounds mode P hcheck hshape he0 hep hpE
  have hb := pointA_bounds mode P hcheck hshape hP.e_lower hep hpE hP.A_lower
    (hP.AB.le.trans hP.B_upper) hML0 hNL0
  have hv := bound_131 mode P hcheck hshape (by cases mode <;> decide)
  have hs : 0 < lowerLine (actualBounds nodes) P :=
    (show (0:ℝ) < ((boundsAt nodes 131).lo:ℝ) by exact_mod_cast hfinite).trans_le hv.1
  exact lower_line_transport hP.AB.le hP.B_upper hP.l_lower.le (hP.lu.trans hP.u_upper)
    hb.1.1 hb.2.2.1.1 hb.2.1.2 hg.1 hs

theorem left_paid (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    (hP : ParameterBounds P) {p : ℝ} (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (hML0 : 0 < lo (actualBounds nodes) 26) (hNL0 : 0 < lo (actualBounds nodes) 53)
    (hfinite : (0:ℚ) < (boundsAt nodes 139).lo) : 0 < leftActual P p := by
  have he0 : 0 < (P.e:ℝ) := lt_of_lt_of_le (by norm_num) hP.e_lower
  have hg := gamma_bounds mode P hcheck hshape he0 hep hpE
  have hb := pointA_bounds mode P hcheck hshape hP.e_lower hep hpE hP.A_lower
    (hP.AB.le.trans hP.B_upper) hML0 hNL0
  have hv := bound_139 mode P hcheck hshape (by cases mode <;> decide)
  have hs : 0 < leftSlope (actualBounds nodes) P :=
    (show (0:ℝ) < ((boundsAt nodes 139).lo:ℝ) by exact_mod_cast hfinite).trans_le hv.1
  exact left_slope_transport hP.l_lower.le (hP.lu.trans hP.u_upper)
    hb.2.2.1.2 hb.2.2.2.2 hg.1 hs

theorem upper_paid (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    (hP : ParameterBounds P) {p : ℝ} (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (hML0 : 0 < lo (actualBounds nodes) 26) (hNL0 : 0 < lo (actualBounds nodes) 53)
    (hindex : 150 < mode.size) (hfinite : (0:ℚ) ≤ (boundsAt nodes 150).lo) :
    0 ≤ upperActual P p := by
  have he0 : 0 < (P.e:ℝ) := lt_of_lt_of_le (by norm_num) hP.e_lower
  have hg := gamma_bounds mode P hcheck hshape he0 hep hpE
  have hb := pointA_bounds mode P hcheck hshape hP.e_lower hep hpE hP.A_lower
    (hP.AB.le.trans hP.B_upper) hML0 hNL0
  have hv := bound_150 mode P hcheck hshape hindex
  have hs : 0 ≤ upperValue (actualBounds nodes) P :=
    (show (0:ℝ) ≤ ((boundsAt nodes 150).lo:ℝ) by exact_mod_cast hfinite).trans hv.1
  exact upper_value_transport (hP.AB.le.trans hP.B_upper) (hP.l_lower.le.trans hP.lu)
    hP.u_upper hb.2.1.1 hb.1.2 hg.2 hs

theorem right_paid (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck .full nodes P = true)
    (hP : ParameterBounds P) {p : ℝ} (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (hML0 : 0 < lo (actualBounds nodes) 161) (hNL0 : 0 < lo (actualBounds nodes) 188)
    (hfinite : (0:ℚ) < (boundsAt nodes 256).lo) : 0 < rightActual P p := by
  have he0 : 0 < (P.e:ℝ) := lt_of_lt_of_le (by norm_num) hP.e_lower
  have hg := gamma_bounds .full P hcheck hshape he0 hep hpE
  have hb := pointB_bounds P hcheck hshape hP.e_lower hep hpE (hP.A_lower.trans hP.AB.le)
    hP.B_upper hML0 hNL0
  have hv := bound_256 .full P hcheck hshape (by decide)
  have hs : 0 < rightSlope (actualBounds nodes) P :=
    (show (0:ℝ) < ((boundsAt nodes 256).lo:ℝ) by exact_mod_cast hfinite).trans_le hv.1
  exact right_slope_transport (hP.l_lower.le.trans hP.lu) hP.u_upper hb.2.2.1.1 hb.2.2.2.1 hg.2 hs
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
