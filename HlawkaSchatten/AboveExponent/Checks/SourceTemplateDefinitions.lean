/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module
public import HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed SemanticAuxiliary

/- From BASE-TYPES-DRAFT.txt; source proposal only. -/
structure TemplateData where
  candidates : Array RatBounds
  powers : Array ((FixedPowerWitness × FixedPowerWitness) ×
    (FixedPowerWitness × FixedPowerWitness))

inductive ValueKind where
  | scalar
  | interval
  deriving DecidableEq

structure ValueRef where
  kind : ValueKind
  node : ℕ

inductive Argument where
  | raw (q : ℚ)
  | ref (v : ValueRef)

inductive SourceExpr where
  | ref (v : ValueRef)
  | input (i : ℕ)
  | raw (q : ℚ)
  | literal (q : ℚ)
  | interval (a : SourceExpr)
  | lower (a : SourceExpr)
  | upper (a : SourceExpr)
  | add (a b : SourceExpr)
  | sub (a b : SourceExpr)
  | mul (a b : SourceExpr)
  | divide (a b : SourceExpr)
  | negate (a : SourceExpr)
  | square (a : SourceExpr)
  | natPower (a : SourceExpr) (n : ℕ)
  | rootHalf (a : SourceExpr)
  | realPower (a q : SourceExpr)
  | maximum (a b : SourceExpr)
  | minimum (a b : SourceExpr)

/- From PARAMETRIC-CORE-DRAFT.txt; source proposal only. -/
structure Backend (M : Type → Type) where
  failure : {α : Type} → M α
  emit : Operation → ValueKind → M ValueRef
  power : ℕ → ℕ → M ValueRef
  checkedRef : ValueRef → M ValueRef
  recordNamed : Fin 43 → ValueRef → M Unit
  recordAuxiliary : Fin 11 → ValueRef → M Unit

section ParametricCore
variable {M : Type → Type} [Monad M]

def intervalRef (backend : Backend M) (v : ValueRef) : M ValueRef :=
  match v.kind with
  | .interval => pure v
  | .scalar => backend.emit (.copy v.node) .interval

def intervalPair (backend : Backend M) (a b : ValueRef) : M (ValueRef × ValueRef) := do
  let a' ← intervalRef backend a
  let b' ← intervalRef backend b
  pure (a', b')

def emitNumber (backend : Backend M) (q : ℚ) : M ValueRef :=
  backend.emit (.rational q) .scalar

def emitPositiveInverse (backend : Backend M) (v : ValueRef) : M ValueRef := do
  let one ← emitNumber backend 1
  let one' ← intervalRef backend one
  backend.emit (.divide one'.node v.node) .interval

def emitAdd (backend : Backend M) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (.add a.node b.node) .scalar
  else
    let (a', b') ← intervalPair backend a b
    backend.emit (.add a'.node b'.node) .interval

def emitSub (backend : Backend M) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (.sub a.node b.node) .scalar
  else
    let (a', b') ← intervalPair backend a b
    let minus ← backend.emit (.negate b'.node) .interval
    backend.emit (.add a'.node minus.node) .interval

def emitMul (backend : Backend M) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (.mul a.node b.node) .scalar
  else
    let (a', b') ← intervalPair backend a b
    backend.emit (.mul a'.node b'.node) .interval

def emitDivide (backend : Backend M) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (.divide a.node b.node) .scalar
  else
    let (a', b') ← intervalPair backend a b
    let inverse ← emitPositiveInverse backend b'
    backend.emit (.mul a'.node inverse.node) .interval

def emitMaximum (backend : Backend M) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (.maximum a.node b.node) .scalar
  else
    let (a', b') ← intervalPair backend a b
    backend.emit (.maximum a'.node b'.node) .interval

def emitMinimum (backend : Backend M) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (.minimum a.node b.node) .scalar
  else
    let (a', b') ← intervalPair backend a b
    backend.emit (.minimum a'.node b'.node) .interval

def emitPower (backend : Backend M) (a q : ValueRef) : M ValueRef :=
  backend.power a.node q.node

def requireInterval (backend : Backend M) (v : ValueRef) : M ValueRef :=
  if v.kind = .interval then pure v else backend.failure

def requireScalar (backend : Backend M) (v : ValueRef) : M ValueRef :=
  if v.kind = .scalar then pure v else backend.failure

def sourceRef (backend : Backend M) : Argument → M ValueRef
  | .raw _ => backend.failure
  | .ref v => pure v

def checkedRef (backend : Backend M) (v : ValueRef) : M ValueRef :=
  backend.checkedRef v

def argumentInterval (backend : Backend M) : Argument → M ValueRef
  | .raw q => do intervalRef backend (← emitNumber backend q)
  | .ref v => intervalRef backend v

def coerceForReceiver (backend : Backend M) (receiver : ValueRef)
    (a : Argument) : M ValueRef :=
  match receiver.kind, a with
  | .scalar, .raw q => emitNumber backend q
  | .scalar, .ref v => requireScalar backend v
  | .interval, a => argumentInterval backend a

def applyBinary (backend : Backend M)
    (operation : Backend M → ValueRef → ValueRef → M ValueRef)
    (reverseRawLeft : Bool) (a b : Argument) : M ValueRef :=
  match a, b with
  | .raw _, .raw _ => backend.failure
  | .raw q, .ref v => do
      let q' ← coerceForReceiver backend v (.raw q)
      if reverseRawLeft then operation backend v q' else operation backend q' v
  | .ref v, .raw q => do
      let q' ← coerceForReceiver backend v (.raw q)
      operation backend v q'
  | .ref v, .ref w => operation backend v w

def applyMethod (backend : Backend M)
    (operation : Backend M → ValueRef → ValueRef → M ValueRef)
    (receiver other : Argument) : M ValueRef :=
  match receiver with
  | .raw _ => backend.failure
  | .ref v => do
      let w ← coerceForReceiver backend v other
      operation backend v w

def compileExpr (backend : Backend M) : SourceExpr → M Argument
  | .ref v => do pure (.ref (← checkedRef backend v))
  | .input i =>
      if i < 3 then do pure (.ref (← backend.emit (.input i) .interval)) else backend.failure
  | .raw q => pure (.raw q)
  | .literal q => do pure (.ref (← emitNumber backend q))
  | .interval a => do pure (.ref (← argumentInterval backend (← compileExpr backend a)))
  | .lower a => do
      let v ← requireInterval backend (← sourceRef backend (← compileExpr backend a))
      pure (.ref (← backend.emit (.endpoint v.node false) .scalar))
  | .upper a => do
      let v ← requireInterval backend (← sourceRef backend (← compileExpr backend a))
      pure (.ref (← backend.emit (.endpoint v.node true) .scalar))
  | .add a b => do
      pure (.ref (← applyBinary backend emitAdd false (← compileExpr backend a) (← compileExpr backend b)))
  | .sub a b => do
      pure (.ref (← applyBinary backend emitSub false (← compileExpr backend a) (← compileExpr backend b)))
  | .mul a b => do
      pure (.ref (← applyBinary backend emitMul true (← compileExpr backend a) (← compileExpr backend b)))
  | .divide a b => do
      pure (.ref (← applyBinary backend emitDivide false (← compileExpr backend a) (← compileExpr backend b)))
  | .maximum a b => do
      pure (.ref (← applyMethod backend emitMaximum (← compileExpr backend a) (← compileExpr backend b)))
  | .minimum a b => do
      pure (.ref (← applyMethod backend emitMinimum (← compileExpr backend a) (← compileExpr backend b)))
  | .negate a => do
      let v ← requireInterval backend (← sourceRef backend (← compileExpr backend a))
      pure (.ref (← backend.emit (.negate v.node) .interval))
  | .square a => do
      let v ← requireInterval backend (← sourceRef backend (← compileExpr backend a))
      pure (.ref (← backend.emit (.square v.node) .interval))
  | .natPower a n => do
      let v ← requireScalar backend (← sourceRef backend (← compileExpr backend a))
      pure (.ref (← backend.emit (.natPower v.node n) .scalar))
  | .rootHalf a => do
      let v ← requireInterval backend (← sourceRef backend (← compileExpr backend a))
      pure (.ref (← backend.emit (.rootHalf v.node) .interval))
  | .realPower a q => do
      let v ← requireInterval backend (← sourceRef backend (← compileExpr backend a))
      let exponent ← argumentInterval backend (← compileExpr backend q)
      pure (.ref (← emitPower backend v exponent))

def keep (backend : Backend M) (e : SourceExpr) : M SourceExpr := do
  pure (.ref (← sourceRef backend (← compileExpr backend e)))

def named (backend : Backend M) (label : Fin 43) (e : SourceExpr) : M Unit := do
  let v ← sourceRef backend (← compileExpr backend e)
  backend.recordNamed label v

def auxiliary (backend : Backend M) (tag : Fin 11) (e : SourceExpr) : M Unit := do
  let v ← sourceRef backend (← compileExpr backend e)
  backend.recordAuxiliary tag v
end ParametricCore

/- From FREE-SOURCE-DRAFT.txt; source proposal only. -/
inductive SourceProgram (α : Type) where
  | done (value : α)
  | failure
  | store (expression : SourceExpr) (next : ValueRef → SourceProgram α)
  | named (label : Fin 43) (expression : SourceExpr) (next : SourceProgram α)
  | auxiliary (tag : Fin 11) (expression : SourceExpr) (next : SourceProgram α)

def sourceBind {α β : Type} : SourceProgram α → (α → SourceProgram β) → SourceProgram β
  | .done value, next => next value
  | .failure, _ => .failure
  | .store e continuation, next => .store e (fun v => sourceBind (continuation v) next)
  | .named label e rest, next => .named label e (sourceBind rest next)
  | .auxiliary tag e rest, next => .auxiliary tag e (sourceBind rest next)

instance : Monad SourceProgram where
  pure := .done
  bind := sourceBind

def sourceKeep (expression : SourceExpr) : SourceProgram SourceExpr :=
  .store expression (fun v => .done (.ref v))

def sourceNamed (label : Fin 43) (expression : SourceExpr) : SourceProgram Unit :=
  .named label expression (.done ())

def sourceAuxiliary (tag : Fin 11) (expression : SourceExpr) : SourceProgram Unit :=
  .auxiliary tag expression (.done ())

def runSourceProgram {M : Type → Type} [Monad M] (backend : Backend M)
    {α : Type} : SourceProgram α → M α
  | .done value => pure value
  | .failure => backend.failure
  | .store e next => do
      let v ← sourceRef backend (← compileExpr backend e)
      runSourceProgram backend (next v)
  | .named label e rest => do
      named backend label e
      runSourceProgram backend rest
  | .auxiliary tag e rest => do
      auxiliary backend tag e
      runSourceProgram backend rest

/- From PROGRAM-DRAFT.txt; source proposal only. -/
local infixl:65 " +ₑ " => SourceExpr.add
local infixl:65 " -ₑ " => SourceExpr.sub
local infixl:70 " *ₑ " => SourceExpr.mul
local infixl:70 " /ₑ " => SourceExpr.divide

structure NormalizedRoots where
  a : SourceExpr
  u : SourceExpr
  r : SourceExpr
  C : SourceExpr
  d : SourceExpr
  nStar : SourceExpr
  PStar : SourceExpr
  h : SourceExpr
  tau : SourceExpr
  lam : SourceExpr
  A : SourceExpr

inductive ProjectedBranch where
  | lower
  | upper

structure ProjectedRoots where
  intervalK : SourceExpr
  exactK : SourceExpr

structure CoefficientRoots where
  cd : SourceExpr
  co : SourceExpr
  cw : SourceExpr
  k0 : SourceExpr
  k1 : SourceExpr
  k2 : SourceExpr

def normalizedSource (p tau mu : SourceExpr) : SourceProgram NormalizedRoots := do
  let a ← sourceKeep (((SourceExpr.raw (3))).interval.realPower ((SourceExpr.raw (-1)) /ₑ p))
  let u ← sourceKeep (((SourceExpr.raw (2)) +ₑ tau.realPower p).realPower ((SourceExpr.raw (-1)) /ₑ p))
  let r ← sourceKeep (((SourceExpr.raw (1)) -ₑ tau) /ₑ (SourceExpr.raw (2)))
  let C ← sourceKeep (((SourceExpr.raw (1)) +ₑ (SourceExpr.raw (2)) *ₑ r.realPower p).realPower ((SourceExpr.raw (-1)) /ₑ p))
  let d ← sourceKeep (tau *ₑ u)
  let ns ← sourceKeep (a /ₑ (((SourceExpr.raw (2)) -ₑ tau) *ₑ u))
  let ps ← sourceKeep ((SourceExpr.raw (2)) *ₑ a /ₑ (((SourceExpr.raw (2)) -ₑ tau) *ₑ C))
  let h ← sourceKeep ((SourceExpr.raw (1)) +ₑ (SourceExpr.raw (2)) *ₑ r)
  sourceNamed ⟨27, by decide⟩ a
  sourceNamed ⟨34, by decide⟩ u
  sourceNamed ⟨25, by decide⟩ C
  sourceNamed ⟨32, by decide⟩ mu
  sourceNamed ⟨29, by decide⟩ d
  sourceNamed ⟨33, by decide⟩ ns
  sourceNamed ⟨26, by decide⟩ ps
  sourceNamed ⟨41, by decide⟩ (tau -ₑ (SourceExpr.literal (7/10)))
  sourceNamed ⟨42, by decide⟩ ((SourceExpr.raw (1)) -ₑ tau)
  sourceNamed ⟨21, by decide⟩ ((SourceExpr.raw (1)) -ₑ C)
  sourceNamed ⟨28, by decide⟩ ((SourceExpr.raw (1)) -ₑ a)
  sourceNamed ⟨35, by decide⟩ ((SourceExpr.raw (1)) -ₑ u)
  sourceNamed ⟨30, by decide⟩ ((SourceExpr.raw (1)) -ₑ d)
  let A ← sourceKeep ((SourceExpr.raw (2)) -ₑ mu)
  pure ⟨a, u, r, C, d, ns, ps, h, tau, mu, A⟩

def projectedSource (p v m0 y0 : SourceExpr)
    (branch : ProjectedBranch) (halfTag radTag : Fin 11) : SourceProgram ProjectedRoots := do
  sourceNamed ⟨6, by decide⟩ (v -ₑ (SourceExpr.literal (1/4)))
  sourceNamed ⟨7, by decide⟩ ((SourceExpr.raw (1)) -ₑ v)
  let H ← sourceKeep ((p -ₑ (SourceExpr.raw (1))) *ₑ ((SourceExpr.raw (1)) -ₑ v) /ₑ (SourceExpr.raw (2)))
  sourceNamed ⟨0, by decide⟩ H
  let (alpha, g, fallback) ← match branch with
    | .lower => do
        sourceAuxiliary halfTag ((SourceExpr.literal (1/2)) -ₑ v.upper)
        let alpha ← sourceKeep ((p -ₑ (SourceExpr.raw (1))) *ₑ (p -ₑ (SourceExpr.raw (2))) *ₑ
          (((SourceExpr.raw (1)) -ₑ (SourceExpr.raw (2)) *ₑ v) /ₑ (SourceExpr.raw (6)) +ₑ
            ((SourceExpr.raw (3)) -ₑ p) *ₑ (((SourceExpr.raw (1)) -ₑ (SourceExpr.raw (3)) *ₑ v).maximum (((SourceExpr.raw (0))).interval)) /ₑ (SourceExpr.raw (24))))
        let g ← sourceKeep ((p -ₑ (SourceExpr.raw (1))) /ₑ p)
        let fallback ← sourceKeep (H.lower -ₑ alpha.upper)
        pure (alpha, g, fallback)
    | .upper => do
        sourceAuxiliary halfTag (v.lower -ₑ (SourceExpr.literal (1/2)))
        let alpha ← sourceKeep ((p -ₑ (SourceExpr.raw (1))) *ₑ (p -ₑ (SourceExpr.raw (2))) *ₑ
          ((SourceExpr.raw (2)) *ₑ v -ₑ (SourceExpr.raw (1))) /ₑ (SourceExpr.raw (6)))
        let g ← sourceKeep ((p -ₑ (SourceExpr.raw (1))) /ₑ (SourceExpr.raw (2)))
        let fallback ← sourceKeep (H.lower -ₑ alpha.upper *ₑ
          ((SourceExpr.raw (1)) /ₑ y0.lower -ₑ (SourceExpr.raw (1))))
        pure (alpha, g, fallback)
  sourceNamed ⟨4, by decide⟩ m0
  sourceNamed ⟨2, by decide⟩ g
  sourceNamed ⟨8, by decide⟩ y0
  sourceNamed ⟨9, by decide⟩ ((SourceExpr.raw (1)) -ₑ y0)
  sourceNamed ⟨1, by decide⟩ alpha.upper
  let rad ← sourceKeep (H.lower.natPower 2 -ₑ
    alpha.upper.natPower 2 /ₑ (m0.lower *ₑ g.lower.natPower 2))
  sourceAuxiliary radTag rad
  let root ← sourceKeep rad.interval.rootHalf
  let k ← sourceKeep (fallback.maximum ((H.lower +ₑ root.lower) /ₑ (SourceExpr.raw (2))))
  sourceNamed ⟨5, by decide⟩ k
  sourceNamed ⟨3, by decide⟩ (H.lower -ₑ k)
  let kI ← sourceKeep k.interval
  pure ⟨kI, k⟩

def coefficientSource (p theta N : SourceExpr)
    (cy : NormalizedRoots) : SourceProgram CoefficientRoots := do
  -- The source for-list creates its scalar1 BEFORE either projected call, not at call1.
  let one ← sourceKeep (SourceExpr.literal (1))
  let v0 ← sourceKeep (theta *ₑ cy.nStar /ₑ N)
  let weight0 ← sourceKeep (cy.A /ₑ N)
  let m00 ← sourceKeep (cy.d.realPower p)
  let k0 ← projectedSource p v0 m00 cy.d .upper ⟨0, by decide⟩ ⟨3, by decide⟩
  let ds0 ← sourceKeep (weight0 *ₑ k0.intervalK *ₑ cy.d.realPower (p -ₑ (SourceExpr.raw (2))))
  let os0 ← sourceKeep (weight0 *ₑ k0.intervalK *ₑ cy.u.realPower (p -ₑ (SourceExpr.raw (2))))
  let v1 ← sourceKeep (theta *ₑ cy.nStar /ₑ one)
  let weight1 ← sourceKeep (cy.A /ₑ one)
  let m01 ← sourceKeep (cy.d.realPower p)
  let k1 ← projectedSource p v1 m01 cy.d .lower ⟨1, by decide⟩ ⟨4, by decide⟩
  let ds1 ← sourceKeep (weight1 *ₑ k1.intervalK *ₑ cy.d.realPower (p -ₑ (SourceExpr.raw (2))))
  let os1 ← sourceKeep (weight1 *ₑ k1.intervalK *ₑ cy.u.realPower (p -ₑ (SourceExpr.raw (2))))
  let v2 ← sourceKeep theta.interval
  let m02 ← sourceKeep ((SourceExpr.literal (1/3))).interval
  let k2 ← projectedSource p v2 m02 cy.a .lower ⟨2, by decide⟩ ⟨5, by decide⟩
  let w ← sourceKeep (cy.lam *ₑ k2.intervalK *ₑ cy.a.realPower (p -ₑ (SourceExpr.raw (2))))
  let cd ← sourceKeep (ds0.lower.minimum ds1.lower)
  let co ← sourceKeep (os0.lower.minimum os1.lower)
  let cw ← sourceKeep w.lower
  sourceNamed ⟨22, by decide⟩ cd
  sourceNamed ⟨23, by decide⟩ co
  sourceNamed ⟨24, by decide⟩ cw
  pure ⟨cd, co, cw, k0.exactK, k1.exactK, k2.exactK⟩

structure PairValueRoots where
  d0 : SourceExpr
  L0 : SourceExpr
  U : SourceExpr
  V0 : SourceExpr
  R0 : SourceExpr

structure StripRoots where
  x : SourceExpr
  y : SourceExpr
  first : SourceExpr
  second : SourceExpr
  value : SourceExpr

structure PairRoots where
  small : SourceExpr
  large : SourceExpr
  strips : List StripRoots

structure FinalRoots where
  D0 : SourceExpr
  D : SourceExpr
  M : SourceExpr
  Z : SourceExpr
  goal : SourceExpr
  smallRatio : SourceExpr
  largeRatio : SourceExpr
  smallMargin : SourceExpr
  largeMargin : SourceExpr

structure J541Roots where
  p : SourceExpr
  theta : SourceExpr
  N : SourceExpr
  normalized : NormalizedRoots
  coefficients : CoefficientRoots
  pairs : PairRoots
  final : FinalRoots

def j541Grid : List ℚ :=
  [3/10,63/200,17/50,19/50,21/50,12/25,27/50,29/50,61/100,63/100,13/20,33/50,67/100,27/40,17/25]

def pairValuesSource (p r C kap cs s T : SourceExpr) : SourceProgram PairValueRoots := do
  let ti ← sourceKeep T.interval
  let tp ← sourceKeep (ti.realPower p)
  let bt ← sourceKeep (((SourceExpr.raw (1)) -ₑ tp).realPower ((SourceExpr.raw (1)) /ₑ p))
  let d0 ← sourceKeep (((SourceExpr.raw (1)) -ₑ bt) /ₑ tp)
  let L0 ← sourceKeep (cs *ₑ d0 +ₑ ((SourceExpr.raw (1)) -ₑ cs) /ₑ tp)
  let U ← sourceKeep ((r *ₑ C /ₑ ti).realPower s)
  let V0 ← sourceKeep (r *ₑ bt /ₑ ti)
  let R0 ← sourceKeep (C *ₑ ((SourceExpr.raw (1)) -ₑ bt.realPower s) /ₑ tp +ₑ
    ((SourceExpr.raw (1)) -ₑ C) /ₑ tp -ₑ kap *ₑ r *ₑ C /ₑ ti)
  pure ⟨d0,L0,U,V0,R0⟩

def pairsSource (p : SourceExpr) (cy : NormalizedRoots) : SourceProgram PairRoots := do
  let Q ← sourceKeep (SourceExpr.literal (3/10))
  let r := cy.r
  let C := cy.C
  let kap ← sourceKeep (((SourceExpr.raw (2))).interval.realPower ((SourceExpr.raw (1)) /ₑ p))
  let eta ← sourceKeep ((SourceExpr.raw (2)) /ₑ kap)
  let s ← sourceKeep (p -ₑ (SourceExpr.raw (1)))
  let b0 ← sourceKeep (((SourceExpr.raw (1)) -ₑ Q.interval.realPower p).realPower ((SourceExpr.raw (1)) /ₑ p))
  let q ← sourceKeep (Q /ₑ b0)
  sourceNamed ⟨13, by decide⟩ (q -ₑ kap *ₑ r)
  let aa ← sourceKeep ((SourceExpr.literal (7/4)) *ₑ s.square *ₑ r.realPower (p -ₑ (SourceExpr.raw (2))) /ₑ p)
  let bb ← sourceKeep (s /ₑ (SourceExpr.raw (2)) *ₑ
    (((SourceExpr.raw (2)) *ₑ r +ₑ q) /ₑ (SourceExpr.raw (3))).realPower (p -ₑ (SourceExpr.raw (2))))
  let small ← sourceKeep (aa.maximum bb /ₑ (C *ₑ b0.realPower ((SourceExpr.raw (2)) *ₑ p -ₑ (SourceExpr.raw (1)))))
  let cs ← sourceKeep (C.realPower s)
  sourceNamed ⟨18, by decide⟩ (cs *ₑ Q -ₑ (SourceExpr.raw (2)) *ₑ r)
  sourceNamed ⟨20, by decide⟩ (kap *ₑ C *ₑ Q.interval.realPower s -ₑ (SourceExpr.raw (2)) *ₑ r.realPower s)
  let start ← pairValuesSource p r C kap cs s Q
  sourceNamed ⟨14, by decide⟩ start.R0
  sourceNamed ⟨16, by decide⟩ ((SourceExpr.raw (1)) -ₑ kap *ₑ start.V0)
  -- ALL fifteen literal nodes precede ALL fifteen values(T) calls, as in the source.
  let grid ← j541Grid.mapM fun t => sourceKeep (.literal t)
  let vals ← grid.mapM fun T => pairValuesSource p r C kap cs s T
  let sides := grid.zip vals
  let windows := sides.zip (sides.drop 1)
  let (large, strips) ← windows.foldlM
    (fun (state : Option SourceExpr × List StripRoots) (window :
        (SourceExpr × PairValueRoots) × (SourceExpr × PairValueRoots)) => do
      let (x, left) := window.1
      let (y, right) := window.2
      sourceNamed ⟨15, by decide⟩ left.R0
      let den1 ← sourceKeep ((SourceExpr.raw (1)) -ₑ kap *ₑ left.V0).square
      let den2 ← sourceKeep ((SourceExpr.raw (1)) +ₑ (SourceExpr.raw (2)) *ₑ eta *ₑ right.V0 +ₑ (SourceExpr.raw (2)) *ₑ right.V0.square)
      sourceNamed ⟨17, by decide⟩ ((SourceExpr.raw (1)) -ₑ kap *ₑ left.V0)
      sourceNamed ⟨19, by decide⟩ den2
      let first ← sourceKeep ((right.L0 -ₑ right.U).square /ₑ den1)
      let second ← sourceKeep ((cs *ₑ right.d0 +ₑ ((SourceExpr.raw (1)) -ₑ cs) /ₑ x.interval.realPower p +ₑ
        eta *ₑ left.U).square /ₑ den2)
      let value ← sourceKeep (y.interval.realPower (p -ₑ (SourceExpr.raw (2))) /ₑ left.R0 *ₑ first.maximum second)
      let next ← match state.1 with
        | none => pure value
        | some old => sourceKeep (old.maximum value)
      pure (some next, state.2 ++ [⟨x,y,first,second,value⟩])) (none, [])
  match large with
  | none => .failure
  | some large => pure ⟨small,large,strips⟩

def finalSource (theta : SourceExpr) (cy : NormalizedRoots)
    (coeff : CoefficientRoots) (pair : PairRoots) : SourceProgram FinalRoots := do
  let K ← sourceKeep (pair.small.maximum pair.large)
  let tu ← sourceKeep cy.tau.upper
  let hu ← sourceKeep cy.h.upper
  sourceAuxiliary ⟨10, by decide⟩ K.lower
  let D0 ← sourceKeep ((SourceExpr.raw (1)) /ₑ coeff.cd +ₑ tu.natPower 2 /ₑ ((SourceExpr.raw (2)) *ₑ coeff.co))
  let nominal ← sourceKeep ((SourceExpr.literal (247/250)) *ₑ ((SourceExpr.raw (2)) *ₑ theta *ₑ cy.PStar) /ₑ K).lower
  let D ← sourceKeep (D0.maximum nominal)
  sourceAuxiliary ⟨9, by decide⟩ (D -ₑ D0)
  let M ← sourceKeep ((SourceExpr.raw (2)) *ₑ coeff.co -ₑ hu.natPower 2 /ₑ D)
  let zsum ← sourceKeep ((SourceExpr.raw (1)) /ₑ ((SourceExpr.raw (2)) *ₑ D))
  let zdiff ← sourceKeep ((SourceExpr.raw (1)) /ₑ ((SourceExpr.literal (3/2)) /ₑ coeff.cw +ₑ (SourceExpr.raw (2)) /ₑ M))
  let Z ← sourceKeep (zsum.minimum zdiff)
  let goal ← sourceKeep ((SourceExpr.raw (4)) *ₑ theta *ₑ cy.PStar.lower *ₑ Z)
  sourceAuxiliary ⟨6, by decide⟩ goal
  let rs ← sourceKeep (pair.small.upper /ₑ goal)
  let rl ← sourceKeep (pair.large.upper /ₑ goal)
  sourceAuxiliary ⟨7, by decide⟩ ((SourceExpr.raw (1)) -ₑ rs)
  sourceAuxiliary ⟨8, by decide⟩ ((SourceExpr.raw (1)) -ₑ rl)
  let ms ← sourceKeep (goal -ₑ pair.small.upper)
  let ml ← sourceKeep (goal -ₑ pair.large.upper)
  sourceNamed ⟨36, by decide⟩ M
  sourceNamed ⟨37, by decide⟩ Z
  sourceNamed ⟨39, by decide⟩ ms
  sourceNamed ⟨38, by decide⟩ ml
  pure ⟨D0,D,M,Z,goal,rs,rl,ms,ml⟩

def j541SourceProgram : SourceProgram J541Roots := do
  let p ← sourceKeep (.input 0)
  let tau ← sourceKeep (.input 1)
  let mu ← sourceKeep (.input 2)
  let theta ← sourceKeep (SourceExpr.literal (52457/200000))
  let cy ← normalizedSource p tau mu
  let N ← sourceKeep (SourceExpr.literal (19/50))
  sourceNamed ⟨40, by decide⟩ ((SourceExpr.raw (3)) *ₑ N -ₑ (SourceExpr.raw (1)) +ₑ
    theta *ₑ ((SourceExpr.raw (3)) *ₑ cy.nStar *ₑ cy.d -ₑ (SourceExpr.raw (1))))
  let coeff ← coefficientSource p theta N cy
  let pair ← pairsSource p cy
  let final ← finalSource theta cy coeff pair
  pure ⟨p,theta,N,cy,coeff,pair,final⟩

/- From GRAPH-BACKEND-DRAFT.txt; source proposal only. -/
structure BuildState where
  nodes : Array Node
  powerNext : ℕ
  named : List NamedGuard
  auxiliary : List AuxiliaryGuard

abbrev Builder (α : Type) := StateT BuildState Option α

def graphEmit (data : TemplateData) (op : Operation) (kind : ValueKind) : Builder ValueRef :=
  fun st => do
    let bounds ← data.candidates[st.nodes.size]?
    pure (⟨kind,st.nodes.size⟩,{ st with nodes := st.nodes.push ⟨op,bounds⟩ })

def graphPower (data : TemplateData) (i j : ℕ) : Builder ValueRef :=
  fun st => do
    let witness ← data.powers[st.powerNext]?
    let (v,st') ← graphEmit data (.realPower i j witness.1 witness.2) .interval st
    pure (v,{ st' with powerNext := st.powerNext + 1 })

def graphCheckedRef (v : ValueRef) : Builder ValueRef :=
  fun st => do
    let _ ← st.nodes[v.node]?
    pure (v,st)

def graphNamed (label : Fin 43) (v : ValueRef) : Builder Unit :=
  modify fun st => { st with named := st.named ++ [⟨label,v.node⟩] }

def graphAuxiliary (tag : Fin 11) (v : ValueRef) : Builder Unit :=
  modify fun st => { st with auxiliary := st.auxiliary ++ [⟨tag,v.node⟩] }

def graphBackend (data : TemplateData) : Backend Builder where
  failure := fun {_} _ => none
  emit := graphEmit data
  power := graphPower data
  checkedRef := graphCheckedRef
  recordNamed := graphNamed
  recordAuxiliary := graphAuxiliary

def runGraphProgram (data : TemplateData) {α : Type} (program : SourceProgram α) : Builder α :=
  runSourceProgram (graphBackend data) program

def emptyBuildState : BuildState :=
  { nodes := #[], powerNext := 0, named := [], auxiliary := [] }

/- From REAL-BACKEND-DRAFT.txt; source proposal only. -/
structure RealState where
  values : Array ℝ
  powerNext : ℕ
  named : List NamedGuard
  auxiliary : List AuxiliaryGuard

abbrev RealBuilder (α : Type) := StateT RealState Option α

noncomputable def realReadOne (values : Array ℝ) (i : ℕ) (f : ℝ → ℝ) : Option ℝ :=
  (values[i]?).map f

noncomputable def realReadTwo (values : Array ℝ) (i j : ℕ) (f : ℝ → ℝ → ℝ) : Option ℝ := do
  let a ← values[i]?
  let b ← values[j]?
  pure (f a b)

noncomputable def realPrimitive (data : TemplateData) (inputs values : Array ℝ) :
    Operation → Option ℝ
  | .input i => inputs[i]?
  | .rational q => some (q : ℝ)
  | .endpoint i upper => do
      let _ ← values[i]?
      let I ← data.candidates[i]?
      pure ((if upper then I.hi else I.lo : ℚ) : ℝ)
  | .copy i => values[i]?
  | .add i j => realReadTwo values i j (fun a b => a + b)
  | .sub i j => realReadTwo values i j (fun a b => a - b)
  | .mul i j => realReadTwo values i j (fun a b => a * b)
  | .divide i j => realReadTwo values i j (fun a b => a / b)
  | .negate i => realReadOne values i (fun a => -a)
  | .square i => realReadOne values i (fun a => a ^ (2 : ℕ))
  | .natPower i n => realReadOne values i (fun a => a ^ n)
  | .rootHalf i => realReadOne values i (fun a => a ^ (1/2 : ℝ))
  | .realPower i j _ _ => realReadTwo values i j (fun a b => a ^ b)
  | .maximum i j => realReadTwo values i j max
  | .minimum i j => realReadTwo values i j min

noncomputable def realEmit (data : TemplateData) (inputs : Array ℝ)
    (op : Operation) (kind : ValueKind) : RealBuilder ValueRef :=
  fun st => do
    let _ ← data.candidates[st.values.size]?
    let value ← realPrimitive data inputs st.values op
    pure (⟨kind,st.values.size⟩,{ st with values := st.values.push value })

noncomputable def realPower (data : TemplateData) (inputs : Array ℝ) (i j : ℕ) : RealBuilder ValueRef :=
  fun st => do
    let witness ← data.powers[st.powerNext]?
    let (v,st') ← realEmit data inputs (.realPower i j witness.1 witness.2) .interval st
    pure (v,{ st' with powerNext := st.powerNext + 1 })

def realCheckedRef (v : ValueRef) : RealBuilder ValueRef :=
  fun st => do
    let _ ← st.values[v.node]?
    pure (v,st)

def realNamed (label : Fin 43) (v : ValueRef) : RealBuilder Unit :=
  modify fun st => { st with named := st.named ++ [⟨label,v.node⟩] }

def realAuxiliary (tag : Fin 11) (v : ValueRef) : RealBuilder Unit :=
  modify fun st => { st with auxiliary := st.auxiliary ++ [⟨tag,v.node⟩] }

noncomputable def realBackend (data : TemplateData) (inputs : Array ℝ) : Backend RealBuilder where
  failure := fun {_} _ => none
  emit := realEmit data inputs
  power := realPower data inputs
  checkedRef := realCheckedRef
  recordNamed := realNamed
  recordAuxiliary := realAuxiliary

noncomputable def runRealProgram (data : TemplateData) (inputs : Array ℝ)
    {α : Type} (program : SourceProgram α) : RealBuilder α :=
  runSourceProgram (realBackend data inputs) program

def emptyRealState : RealState :=
  { values := #[], powerNext := 0, named := [], auxiliary := [] }

/- From ENTRY-DRAFT.txt; source proposal only. -/
def j541Inputs : Array RatBounds :=
  #[⟨541/200,271/100⟩,
    ⟨1991784058511257/2000000000000000,1⟩,
    ⟨499362824659427/500000000000000,1⟩]

structure NormalizedRootIds where
  a : ℕ
  u : ℕ
  r : ℕ
  C : ℕ
  d : ℕ
  nStar : ℕ
  PStar : ℕ
  h : ℕ
  tau : ℕ
  lam : ℕ
  A : ℕ

structure CoefficientRootIds where
  cd : ℕ
  co : ℕ
  cw : ℕ
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ

structure StripRootIds where
  x : ℕ
  y : ℕ
  first : ℕ
  second : ℕ
  value : ℕ

structure PairRootIds where
  small : ℕ
  large : ℕ
  strips : List StripRootIds

structure FinalRootIds where
  D0 : ℕ
  D : ℕ
  M : ℕ
  Z : ℕ
  goal : ℕ
  smallRatio : ℕ
  largeRatio : ℕ
  smallMargin : ℕ
  largeMargin : ℕ

structure TailRootIds where
  p : ℕ
  theta : ℕ
  N : ℕ
  normalized : NormalizedRootIds
  coefficients : CoefficientRootIds
  pairs : PairRootIds
  final : FinalRootIds

structure CompiledTail where
  nodes : List Node
  named : List NamedGuard
  auxiliary : List AuxiliaryGuard
  roots : TailRootIds
  powersUsed : ℕ

def rootId (nodeCount : ℕ) (expected : ValueKind) : SourceExpr → Option ℕ
  | .ref v => if v.kind = expected ∧ v.node < nodeCount then some v.node else none
  | _ => none

def normalizedIds (n : ℕ) (q : NormalizedRoots) : Option NormalizedRootIds := do
  pure ⟨(← rootId n .interval q.a), (← rootId n .interval q.u),
    (← rootId n .interval q.r), (← rootId n .interval q.C),
    (← rootId n .interval q.d), (← rootId n .interval q.nStar),
    (← rootId n .interval q.PStar), (← rootId n .interval q.h),
    (← rootId n .interval q.tau), (← rootId n .interval q.lam),
    (← rootId n .interval q.A)⟩

def coefficientIds (n : ℕ) (q : CoefficientRoots) : Option CoefficientRootIds := do
  pure ⟨(← rootId n .scalar q.cd), (← rootId n .scalar q.co),
    (← rootId n .scalar q.cw), (← rootId n .scalar q.k0),
    (← rootId n .scalar q.k1), (← rootId n .scalar q.k2)⟩

def stripIds (n : ℕ) (q : StripRoots) : Option StripRootIds := do
  pure ⟨(← rootId n .scalar q.x), (← rootId n .scalar q.y),
    (← rootId n .interval q.first), (← rootId n .interval q.second),
    (← rootId n .interval q.value)⟩

def pairIds (n : ℕ) (q : PairRoots) : Option PairRootIds := do
  pure ⟨(← rootId n .interval q.small), (← rootId n .interval q.large),
    (← q.strips.mapM (stripIds n))⟩

def finalIds (n : ℕ) (q : FinalRoots) : Option FinalRootIds := do
  pure ⟨(← rootId n .scalar q.D0), (← rootId n .scalar q.D),
    (← rootId n .scalar q.M), (← rootId n .scalar q.Z),
    (← rootId n .scalar q.goal), (← rootId n .scalar q.smallRatio),
    (← rootId n .scalar q.largeRatio), (← rootId n .scalar q.smallMargin),
    (← rootId n .scalar q.largeMargin)⟩

def tailIds (n : ℕ) (q : J541Roots) : Option TailRootIds := do
  pure ⟨(← rootId n .interval q.p), (← rootId n .scalar q.theta),
    (← rootId n .scalar q.N), (← normalizedIds n q.normalized),
    (← coefficientIds n q.coefficients), (← pairIds n q.pairs), (← finalIds n q.final)⟩

def instantiateJ541 (data : TemplateData) : Option CompiledTail := do
  let (roots, st) ← runGraphProgram data j541SourceProgram
    { nodes := #[], powerNext := 0, named := [], auxiliary := [] }
  let ids ← tailIds st.nodes.size roots
  if st.nodes.size = data.candidates.size ∧ st.powerNext = data.powers.size ∧
      st.named.length = 98 ∧ st.auxiliary.length = 11 ∧ ids.pairs.strips.length = 14 then
    some ⟨st.nodes.toList,st.named,st.auxiliary,ids,st.powerNext⟩
  else none

def j541Check (data : TemplateData) : Bool :=
  match instantiateJ541 data with
  | none => false
  | some packet => jointGraphCheck j541Inputs packet.nodes packet.named packet.auxiliary

/- From REAL-DENOTATION-DRAFT.txt; source proposal only. -/
structure RealNormalizedRoots where
  a : ℝ
  u : ℝ
  r : ℝ
  C : ℝ
  d : ℝ
  nStar : ℝ
  PStar : ℝ
  h : ℝ
  tau : ℝ
  lam : ℝ
  A : ℝ

structure RealCoefficientRoots where
  cd : ℝ
  co : ℝ
  cw : ℝ
  k0 : ℝ
  k1 : ℝ
  k2 : ℝ

structure RealStripRoots where
  x : ℝ
  y : ℝ
  first : ℝ
  second : ℝ
  value : ℝ

structure RealFinalRoots where
  D0 : ℝ
  D : ℝ
  M : ℝ
  Z : ℝ
  goal : ℝ
  smallRatio : ℝ
  largeRatio : ℝ
  smallMargin : ℝ
  largeMargin : ℝ

structure RealPairRoots where
  small : ℝ
  large : ℝ
  strips : List RealStripRoots

structure RealTailRoots where
  p : ℝ
  theta : ℝ
  N : ℝ
  normalized : RealNormalizedRoots
  coefficients : RealCoefficientRoots
  pairs : RealPairRoots
  final : RealFinalRoots

structure SourceDenotation where
  roots : RealTailRoots
  rootIds : TailRootIds
  values : Array ℝ
  named : List (Fin 43 × ℝ)
  auxiliary : List (Fin 11 × ℝ)

noncomputable def readRealNormalizedRoots (values : Array ℝ) (ids : NormalizedRootIds) : Option RealNormalizedRoots := do
  pure ⟨
    (← values[ids.a]?), (← values[ids.u]?), (← values[ids.r]?),
    (← values[ids.C]?), (← values[ids.d]?), (← values[ids.nStar]?),
    (← values[ids.PStar]?), (← values[ids.h]?), (← values[ids.tau]?),
    (← values[ids.lam]?), (← values[ids.A]?)⟩

noncomputable def readRealCoefficientRoots (values : Array ℝ) (ids : CoefficientRootIds) : Option RealCoefficientRoots := do
  pure ⟨
    (← values[ids.cd]?), (← values[ids.co]?), (← values[ids.cw]?),
    (← values[ids.k0]?), (← values[ids.k1]?), (← values[ids.k2]?)⟩

noncomputable def readRealStripRoots (values : Array ℝ) (ids : StripRootIds) : Option RealStripRoots := do
  pure ⟨
    (← values[ids.x]?), (← values[ids.y]?), (← values[ids.first]?),
    (← values[ids.second]?), (← values[ids.value]?)⟩

noncomputable def readRealFinalRoots (values : Array ℝ) (ids : FinalRootIds) : Option RealFinalRoots := do
  pure ⟨
    (← values[ids.D0]?), (← values[ids.D]?), (← values[ids.M]?),
    (← values[ids.Z]?), (← values[ids.goal]?), (← values[ids.smallRatio]?),
    (← values[ids.largeRatio]?), (← values[ids.smallMargin]?), (← values[ids.largeMargin]?)⟩

noncomputable def readRealPairRoots (values : Array ℝ) (ids : PairRootIds) : Option RealPairRoots := do
  pure ⟨(← values[ids.small]?), (← values[ids.large]?), (← ids.strips.mapM (readRealStripRoots values))⟩

noncomputable def readRealTailRoots (values : Array ℝ) (ids : TailRootIds) : Option RealTailRoots := do
  pure ⟨(← values[ids.p]?), (← values[ids.theta]?), (← values[ids.N]?),
    (← readRealNormalizedRoots values ids.normalized),
    (← readRealCoefficientRoots values ids.coefficients),
    (← readRealPairRoots values ids.pairs), (← readRealFinalRoots values ids.final)⟩

noncomputable def readNamedValues (values : Array ℝ) (guards : List NamedGuard) :
    Option (List (Fin 43 × ℝ)) :=
  guards.mapM fun g => do
    let value ← values[g.node]?
    pure (g.label,value)

noncomputable def readAuxiliaryValues (values : Array ℝ) (guards : List AuxiliaryGuard) :
    Option (List (Fin 11 × ℝ)) :=
  guards.mapM fun g => do
    let value ← values[g.node]?
    pure (g.tag,value)

noncomputable def j541Denotation (data : TemplateData) (p tau mu : ℝ) : Option SourceDenotation := do
  let (sourceRoots,st) ← runRealProgram data #[p,tau,mu] j541SourceProgram emptyRealState
  let ids ← tailIds st.values.size sourceRoots
  if st.values.size = data.candidates.size ∧ st.powerNext = data.powers.size ∧
      st.named.length = 98 ∧ st.auxiliary.length = 11 ∧ ids.pairs.strips.length = 14 then
    let roots ← readRealTailRoots st.values ids
    let named ← readNamedValues st.values st.named
    let auxiliary ← readAuxiliaryValues st.values st.auxiliary
    some ⟨roots,ids,st.values,named,auxiliary⟩
  else none

noncomputable def normalizedModel (p tau mu : ℝ) : RealNormalizedRoots :=
  let a := (3 : ℝ) ^ (-1 / p)
  let u := (2 + tau ^ p) ^ (-1 / p)
  let r := (1 - tau) / 2
  let C := (1 + 2 * r ^ p) ^ (-1 / p)
  ⟨a,u,r,C,tau*u,a/((2-tau)*u),2*a/((2-tau)*C),1+2*r,tau,mu,2-mu⟩

/- From CORRECTNESS-TYPES-DRAFT.txt; source proposal only. -/
def argumentInRange (n : ℕ) : Argument → Prop
  | .raw _ => True
  | .ref v => v.node < n

def SourceStateRelation (data : TemplateData) (inputs : Array ℝ)
    (graph : BuildState) (real : RealState) : Prop :=
  graph.nodes.size = real.values.size ∧ graph.nodes.size ≤ data.candidates.size ∧
  graph.powerNext = real.powerNext ∧ graph.powerNext ≤ data.powers.size ∧
  graph.named = real.named ∧ graph.auxiliary = real.auxiliary ∧
  graph.nodes.toList.map Node.bounds = data.candidates.toList.take graph.nodes.size ∧
  evalGraph inputs.toList graph.nodes.toList = some real.values.toList

def shapeWitness : FixedPowerWitness where
  lowerNumerator := 0
  lowerInteger := 0
  lowerTrace := []
  lowerResult := RatBounds.point 1
  upperNumerator := 0
  upperInteger := 0
  upperTrace := []
  upperResult := RatBounds.point 1

def erasePowerWitnesses : Operation → Operation
  | .realPower i j _ _ =>
      .realPower i j (shapeWitness,shapeWitness) (shapeWitness,shapeWitness)
  | op => op

def J541Frame (p tau mu : ℝ) : Prop :=
  List.Forall₂ Contains j541Inputs.toList [p,tau,mu]

def j541NamedLabelIds : List ℕ :=
  [27,34,25,32,29,33,26,41,42,21,28,35,30] ++ [40] ++
    (List.replicate 3 [6,7,0,4,2,8,9,1,5,3]).flatten ++ [22,23,24] ++
    [13,18,20,14,16] ++ (List.replicate 14 [15,17,19]).flatten ++ [36,37,39,38]

def j541AuxiliaryTags : List ℕ :=
  [0,3,1,4,2,5,10,9,6,7,8]

theorem instantiateJ541_consumes {data : TemplateData} {packet : CompiledTail}
    (h : instantiateJ541 data = some packet) :
    packet.nodes.length = data.candidates.size ∧ packet.powersUsed = data.powers.size ∧
      packet.named.length = 98 ∧ packet.auxiliary.length = 11 ∧ packet.roots.pairs.strips.length = 14 := by
  cases hrun : runGraphProgram data j541SourceProgram
      { nodes := #[], powerNext := 0, named := [], auxiliary := [] } with
  | none => simp [instantiateJ541, hrun] at h
  | some result =>
      rcases result with ⟨roots, st⟩
      cases hids : tailIds st.nodes.size roots with
      | none => simp [instantiateJ541, hrun, hids] at h
      | some ids =>
          by_cases hc : st.nodes.size = data.candidates.size ∧ st.powerNext = data.powers.size ∧
              st.named.length = 98 ∧ st.auxiliary.length = 11 ∧ ids.pairs.strips.length = 14
          · have hp : some (CompiledTail.mk st.nodes.toList st.named st.auxiliary ids st.powerNext) =
                some packet := by
              simpa [instantiateJ541, hrun, hids, if_pos hc] using h
            have he : CompiledTail.mk st.nodes.toList st.named st.auxiliary ids st.powerNext = packet :=
              Option.some.inj hp
            subst packet
            rcases hc with ⟨hcount, hpower, hnamed, haux, hstrips⟩
            exact ⟨by simpa only [Array.length_toList] using hcount, hpower, hnamed, haux, hstrips⟩
          · simp [instantiateJ541, hrun, hids, hc] at h

end HlawkaSchatten.AboveExponent.Checks.SourceTemplate
