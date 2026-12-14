module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleEvaluationBlock01
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_775 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 775) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 775 = (skeleton B thetaQ Dq).take 774 ++
      [(skeleton B thetaQ Dq).getD 774 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_774 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_776 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 776) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 776 = (skeleton B thetaQ Dq).take 775 ++
      [(skeleton B thetaQ Dq).getD 775 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_775 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_777 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 777) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 777 = (skeleton B thetaQ Dq).take 776 ++
      [(skeleton B thetaQ Dq).getD 776 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_776 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_778 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 778) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 778 = (skeleton B thetaQ Dq).take 777 ++
      [(skeleton B thetaQ Dq).getD 777 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_777 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_779 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 779) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 779 = (skeleton B thetaQ Dq).take 778 ++
      [(skeleton B thetaQ Dq).getD 778 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_778 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_780 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 780) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 780 = (skeleton B thetaQ Dq).take 779 ++
      [(skeleton B thetaQ Dq).getD 779 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_779 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_781 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 781) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 781 = (skeleton B thetaQ Dq).take 780 ++
      [(skeleton B thetaQ Dq).getD 780 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_780 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_782 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 782) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 782 = (skeleton B thetaQ Dq).take 781 ++
      [(skeleton B thetaQ Dq).getD 781 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_781 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_783 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 783) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 783 = (skeleton B thetaQ Dq).take 782 ++
      [(skeleton B thetaQ Dq).getD 782 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_782 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_784 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 784) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 784 = (skeleton B thetaQ Dq).take 783 ++
      [(skeleton B thetaQ Dq).getD 783 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_783 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_785 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 785) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 785 = (skeleton B thetaQ Dq).take 784 ++
      [(skeleton B thetaQ Dq).getD 784 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_784 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_786 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 786) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 786 = (skeleton B thetaQ Dq).take 785 ++
      [(skeleton B thetaQ Dq).getD 785 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_785 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_787 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 787) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 787 = (skeleton B thetaQ Dq).take 786 ++
      [(skeleton B thetaQ Dq).getD 786 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_786 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_788 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 788) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 788 = (skeleton B thetaQ Dq).take 787 ++
      [(skeleton B thetaQ Dq).getD 787 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_787 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_789 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 789) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 789 = (skeleton B thetaQ Dq).take 788 ++
      [(skeleton B thetaQ Dq).getD 788 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_788 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_790 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 790) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 790 = (skeleton B thetaQ Dq).take 789 ++
      [(skeleton B thetaQ Dq).getD 789 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_789 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_791 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 791) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 791 = (skeleton B thetaQ Dq).take 790 ++
      [(skeleton B thetaQ Dq).getD 790 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_790 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_792 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 792) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 792 = (skeleton B thetaQ Dq).take 791 ++
      [(skeleton B thetaQ Dq).getD 791 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_791 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_793 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 793) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 793 = (skeleton B thetaQ Dq).take 792 ++
      [(skeleton B thetaQ Dq).getD 792 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_792 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_794 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 794) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 794 = (skeleton B thetaQ Dq).take 793 ++
      [(skeleton B thetaQ Dq).getD 793 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_793 B thetaQ Dq p tau mu]
  rfl
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
