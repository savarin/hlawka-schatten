module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_504 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 504) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 504 = (skeleton B thetaQ Dq).take 503 ++
      [(skeleton B thetaQ Dq).getD 503 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_503 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_505 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 505) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 505 = (skeleton B thetaQ Dq).take 504 ++
      [(skeleton B thetaQ Dq).getD 504 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_504 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_506 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 506) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 506 = (skeleton B thetaQ Dq).take 505 ++
      [(skeleton B thetaQ Dq).getD 505 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_505 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_507 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 507) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 507 = (skeleton B thetaQ Dq).take 506 ++
      [(skeleton B thetaQ Dq).getD 506 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_506 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_508 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 508) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 508 = (skeleton B thetaQ Dq).take 507 ++
      [(skeleton B thetaQ Dq).getD 507 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_507 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_509 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 509) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 509 = (skeleton B thetaQ Dq).take 508 ++
      [(skeleton B thetaQ Dq).getD 508 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_508 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_510 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 510) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 510 = (skeleton B thetaQ Dq).take 509 ++
      [(skeleton B thetaQ Dq).getD 509 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_509 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_511 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 511) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 511 = (skeleton B thetaQ Dq).take 510 ++
      [(skeleton B thetaQ Dq).getD 510 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_510 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_512 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 512) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 512 = (skeleton B thetaQ Dq).take 511 ++
      [(skeleton B thetaQ Dq).getD 511 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_511 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_513 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 513) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 513 = (skeleton B thetaQ Dq).take 512 ++
      [(skeleton B thetaQ Dq).getD 512 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_512 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_514 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 514) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 514 = (skeleton B thetaQ Dq).take 513 ++
      [(skeleton B thetaQ Dq).getD 513 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_513 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_515 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 515) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 515 = (skeleton B thetaQ Dq).take 514 ++
      [(skeleton B thetaQ Dq).getD 514 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_514 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_516 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 516) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 516 = (skeleton B thetaQ Dq).take 515 ++
      [(skeleton B thetaQ Dq).getD 515 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_515 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_517 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 517) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 517 = (skeleton B thetaQ Dq).take 516 ++
      [(skeleton B thetaQ Dq).getD 516 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_516 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_518 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 518) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 518 = (skeleton B thetaQ Dq).take 517 ++
      [(skeleton B thetaQ Dq).getD 517 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_517 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_519 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 519) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 519 = (skeleton B thetaQ Dq).take 518 ++
      [(skeleton B thetaQ Dq).getD 518 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_518 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_520 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 520) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 520 = (skeleton B thetaQ Dq).take 519 ++
      [(skeleton B thetaQ Dq).getD 519 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_519 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_521 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 521) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 521 = (skeleton B thetaQ Dq).take 520 ++
      [(skeleton B thetaQ Dq).getD 520 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_520 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_522 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 522) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 522 = (skeleton B thetaQ Dq).take 521 ++
      [(skeleton B thetaQ Dq).getD 521 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_521 B thetaQ Dq p tau mu]
  rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_523 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 523) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 523 = (skeleton B thetaQ Dq).take 522 ++
      [(skeleton B thetaQ Dq).getD 522 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_522 B thetaQ Dq p tau mu]
  rfl
end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
