module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch011
public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch012
/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(1223 / 6250), (277 / 625), (12407 / 25000)]
def params0 : FloorParameters :=
  ⟨5,0,![(21 / 25), (6 / 25), (19 / 625)],xyz,(118019 / 312500),(55447 / 390625),(1941241 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked551 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow551.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked552 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow552.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked553 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow553.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked554 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow554.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked555 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow555.row = true := by
  decide +kernel
def params1 : FloorParameters :=
  ⟨5,1,![(21 / 25), (6 / 25), (6 / 25)],xyz,(1969 / 5000),(55447 / 390625),(45759 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked556 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow556.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked557 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow557.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked558 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow558.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked559 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow559.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked560 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow560.row = true := by
  decide +kernel
def params2 : FloorParameters :=
  ⟨5,2,![(21 / 25), (19 / 50), (19 / 50)],xyz,(419 / 1000),(32368 / 390625),(55167 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked561 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow561.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked562 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow562.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked563 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow563.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked564 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow564.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked565 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow565.row = true := by
  decide +kernel
def params3 : FloorParameters :=
  ⟨5,3,![(21 / 25), (12 / 25), (76 / 625)],xyz,(255877 / 625000),(19663 / 390625),(1637203 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked566 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow566.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked567 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow567.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked568 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow568.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked569 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow569.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked570 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow570.row = true := by
  decide +kernel
def params4 : FloorParameters :=
  ⟨5,4,![(21 / 25), (12 / 25), (19 / 50)],xyz,(4293 / 10000),(19663 / 390625),(7454 / 78125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked571 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow571.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked572 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow572.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked573 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow573.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked574 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow574.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked575 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow575.row = true := by
  decide +kernel
def params5 : FloorParameters :=
  ⟨5,5,![(1 / 1), (6 / 25), (57 / 625)],xyz,(31933 / 78125),(55447 / 390625),(1824973 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked576 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow576.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked577 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow577.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked578 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow578.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked579 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow579.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked580 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow580.row = true := by
  decide +kernel
def params6 : FloorParameters :=
  ⟨5,6,![(1 / 1), (6 / 25), (6 / 25)],xyz,(2101 / 5000),(55447 / 390625),(50359 / 312500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked581 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow581.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked582 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow582.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked583 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow583.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked584 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow584.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked585 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow585.row = true := by
  decide +kernel
def params7 : FloorParameters :=
  ⟨5,7,![(1 / 1), (19 / 50), (19 / 50)],xyz,(2227 / 5000),(32368 / 390625),(64367 / 625000)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked586 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow586.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked587 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow587.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked588 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow588.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked589 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow589.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked590 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow590.row = true := by
  decide +kernel
def params8 : FloorParameters :=
  ⟨5,8,![(1 / 1), (12 / 25), (114 / 625)],xyz,(275303 / 625000),(19663 / 390625),(1542367 / 7812500)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked591 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow591.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked592 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow592.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked593 : params8.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow593.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked594 : params8.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow594.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked595 : params8.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow595.row = true := by
  decide +kernel
def params9 : FloorParameters :=
  ⟨5,9,![(1 / 1), (12 / 25), (19 / 50)],xyz,(4557 / 10000),(19663 / 390625),(8604 / 78125)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked596 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow596.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked597 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow597.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked598 : params9.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow598.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked599 : params9.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow599.row = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked600 : params9.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow600.row = true := by
  decide +kernel
end HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
