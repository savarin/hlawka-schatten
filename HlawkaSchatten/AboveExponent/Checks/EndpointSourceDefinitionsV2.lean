module
public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateProgramCorrectness
/-! Canonical final endpoint source, preserving own producer evaluation and raw-left multiplication order. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.SourceTemplate
local infixl:65 " +ₑ " => SourceExpr.add
local infixl:65 " -ₑ " => SourceExpr.sub
local infixl:70 " *ₑ " => SourceExpr.mul
local infixl:70 " /ₑ " => SourceExpr.divide

def normalizedEndpointSource (p tau mu : SourceExpr) : SourceProgram NormalizedRoots := do
  let a ← sourceKeep (((SourceExpr.raw (3))).interval.realPower ((SourceExpr.raw (-1)) /ₑ p))
  let u ← sourceKeep (((SourceExpr.raw (2)) +ₑ tau.realPower p).realPower ((SourceExpr.raw (-1)) /ₑ p))
  let r ← sourceKeep (((SourceExpr.raw (1)) -ₑ tau) /ₑ (SourceExpr.raw (2)))
  let rp ← sourceKeep (r.realPower p)
  let C ← sourceKeep (((SourceExpr.raw (1)) +ₑ (SourceExpr.literal (2)) *ₑ rp).realPower ((SourceExpr.raw (-1)) /ₑ p))
  let d ← sourceKeep (tau *ₑ u)
  let ns ← sourceKeep (a /ₑ (((SourceExpr.raw (2)) -ₑ tau) *ₑ u))
  let ps ← sourceKeep ((SourceExpr.literal (2)) *ₑ a /ₑ (((SourceExpr.raw (2)) -ₑ tau) *ₑ C))
  let h ← sourceKeep ((SourceExpr.raw (1)) +ₑ (SourceExpr.literal (2)) *ₑ r)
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

def normalizedEndpointProgram : SourceProgram NormalizedRoots := do
  let p ← sourceKeep (.input 0)
  let tau ← sourceKeep (.input 1)
  let mu ← sourceKeep (.input 2)
  normalizedEndpointSource p tau mu

theorem normalizedEndpointProgram_scoped : ProgramInputScoped 3 normalizedEndpointProgram := by
  simp [normalizedEndpointProgram, normalizedEndpointSource, sourceKeep, sourceNamed,
    Bind.bind, Pure.pure, instMonadSourceProgram, sourceBind, ProgramInputScoped, InputScoped]

end HlawkaSchatten.AboveExponent.Checks.SourceTemplate
