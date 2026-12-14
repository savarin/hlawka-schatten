module
public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_755 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 755) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 755 = (skeleton B thetaQ Dq).take 754 ++
      [(skeleton B thetaQ Dq).getD 754 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_754 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_756 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 756) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 756 = (skeleton B thetaQ Dq).take 755 ++
      [(skeleton B thetaQ Dq).getD 755 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_755 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_757 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 757) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 757 = (skeleton B thetaQ Dq).take 756 ++
      [(skeleton B thetaQ Dq).getD 756 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_756 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_758 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 758) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 758 = (skeleton B thetaQ Dq).take 757 ++
      [(skeleton B thetaQ Dq).getD 757 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_757 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_759 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 759) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 759 = (skeleton B thetaQ Dq).take 758 ++
      [(skeleton B thetaQ Dq).getD 758 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_758 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_760 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 760) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 760 = (skeleton B thetaQ Dq).take 759 ++
      [(skeleton B thetaQ Dq).getD 759 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_759 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_761 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 761) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 761 = (skeleton B thetaQ Dq).take 760 ++
      [(skeleton B thetaQ Dq).getD 760 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_760 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_762 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 762) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 762 = (skeleton B thetaQ Dq).take 761 ++
      [(skeleton B thetaQ Dq).getD 761 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_761 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_763 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 763) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 763 = (skeleton B thetaQ Dq).take 762 ++
      [(skeleton B thetaQ Dq).getD 762 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_762 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_764 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 764) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 764 = (skeleton B thetaQ Dq).take 763 ++
      [(skeleton B thetaQ Dq).getD 763 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_763 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_765 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 765) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 765 = (skeleton B thetaQ Dq).take 764 ++
      [(skeleton B thetaQ Dq).getD 764 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_764 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_766 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 766) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 766 = (skeleton B thetaQ Dq).take 765 ++
      [(skeleton B thetaQ Dq).getD 765 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_765 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_767 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 767) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 767 = (skeleton B thetaQ Dq).take 766 ++
      [(skeleton B thetaQ Dq).getD 766 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_766 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_768 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 768) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 768 = (skeleton B thetaQ Dq).take 767 ++
      [(skeleton B thetaQ Dq).getD 767 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_767 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_769 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 769) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 769 = (skeleton B thetaQ Dq).take 768 ++
      [(skeleton B thetaQ Dq).getD 768 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_768 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_770 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 770) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 770 = (skeleton B thetaQ Dq).take 769 ++
      [(skeleton B thetaQ Dq).getD 769 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_769 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_771 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 771) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 771 = (skeleton B thetaQ Dq).take 770 ++
      [(skeleton B thetaQ Dq).getD 770 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_770 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_772 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 772) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 772 = (skeleton B thetaQ Dq).take 771 ++
      [(skeleton B thetaQ Dq).getD 771 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_771 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_773 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 773) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 773 = (skeleton B thetaQ Dq).take 772 ++
      [(skeleton B thetaQ Dq).getD 772 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_772 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_774 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 774) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 774 = (skeleton B thetaQ Dq).take 773 ++
      [(skeleton B thetaQ Dq).getD 773 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_773 B thetaQ Dq p tau mu]
  rfl
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
