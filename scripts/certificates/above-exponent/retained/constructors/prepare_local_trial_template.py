# Default paths and direct execution disabled by the F1 packaging adapter.
"""Actual local-trial semantic template, exact rational coupling and original three prefix modes."""
from pathlib import Path
from fractions import Fraction
import json, hashlib
F = None
W = None
NS = 'HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate'
N = 257

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def q(x):
    x = Fraction(x)
    return '(' + str(x.numerator) + ')' if x.denominator == 1 else '(' + str(x.numerator) + ' / ' + str(x.denominator) + ')'

def arg(i):
    return f'(v{i} B P)'

def vals(k):
    return '[' + ', '.join((arg(i) for i in range(k))) + ']'

def main():
    data = json.loads((F / 'local-run1/trial544.json').read_text())
    nodes = data['nodes']
    var = {int(i): k for i, k in json.loads((F / 'LOCAL-TRIAL-PARAMETER-MAP-v1.json').read_text())['variable_rational_nodes'].items()}
    form = {k: 'P.' + k for k in ['e', 'E', 'A', 'B', 'l', 'u']}
    form.update(inv_e='(P.e)⁻¹', inv_E='(P.E)⁻¹', eminus1='(P.e-1)', Eminus1='(P.E-1)', zA='((1-P.A)/2)', zB='((1-P.B)/2)')
    p = W / 'LocalTrialTemplate.lean'
    assert not p.exists()
    s = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure', 'public import HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosuresV2', '/-! Original615-point formulas; all e/E/A/B/l/u and reciprocal/half-gap leaves remain exactly coupled. -/', '@[expose] public section', 'namespace ' + NS, 'open HlawkaSchatten.BelowExponent.Vertex', 'open HlawkaSchatten.AboveExponent.Checks', 'open RationalInterval ArithmeticGraph SourceTemplate', 'structure Parameters where', '  e : ℚ', '  E : ℚ', '  A : ℚ', '  B : ℚ', '  l : ℚ', '  u : ℚ', '  deriving DecidableEq', 'inductive Mode where', '  | short | medium | full', '  deriving DecidableEq', 'def Mode.size : Mode → ℕ', '  | .short => 140', '  | .medium => 151', '  | .full => 257', 'def skeleton (B : Fin 257 → RatBounds) (P : Parameters) : List Node := [']
    for i, n in enumerate(nodes):
        op, a = (n['operation'], n['arguments'])
        if op == 'realPower':
            e = f'.realPower {a[0]} {a[1]} (shapeWitness,shapeWitness) (shapeWitness,shapeWitness)'
        elif op == 'rational':
            e = '.rational ' + ('(' + form[var[i]] + ')' if i in var else q(a[0]))
        elif op == 'endpoint':
            e = f'.endpoint {a[0]} ' + str(a[1]).lower()
        else:
            e = '.' + op + ' ' + ' '.join(map(str, a))
        s.append(f'  ⟨{e}, B ⟨{i}, by decide⟩⟩' + (',' if i + 1 < N else ']'))
    for i, n in enumerate(nodes):
        op, a = (n['operation'], n['arguments'])
        if op == 'rational':
            e = '((' + form[var[i]] + ' : ℚ) : ℝ)' if i in var else f'(({q(a[0])} : ℚ) : ℝ)'
        elif op == 'endpoint':
            e = f'((B ⟨{a[0]}, by decide⟩).' + ('hi' if a[1] else 'lo') + ' : ℝ)'
        elif op == 'copy':
            e = arg(a[0])
        elif op in ['add', 'sub', 'mul', 'divide', 'realPower']:
            e = arg(a[0]) + ' ' + {'add': '+', 'sub': '-', 'mul': '*', 'divide': '/', 'realPower': '^'}[op] + ' ' + arg(a[1])
        elif op == 'negate':
            e = '-' + arg(a[0])
        elif op in ['natPower', 'square']:
            e = arg(a[0]) + ' ^ (' + str(a[1] if op == 'natPower' else 2) + ' : ℕ)'
        elif op == 'rootHalf':
            e = arg(a[0]) + ' ^ (1/2 : ℝ)'
        elif op in ['maximum', 'minimum']:
            e = ('max' if op == 'maximum' else 'min') + ' ' + arg(a[0]) + ' ' + arg(a[1])
        else:
            raise ValueError((i, op))
        s.append(f'noncomputable def v{i} (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := {e}')
    s += ['noncomputable def values (B : Fin 257 → RatBounds) (P : Parameters) : List ℝ := ' + vals(N), 'theorem first_node (B : Fin 257 → RatBounds) (P : Parameters) :', '    evalGraph [] ((skeleton B P).take 1) = some [v0 B P] := by rfl', 'end ' + NS]
    p.write_text('\n'.join(s) + '\n')
    specs = [dict(j=544, kind='local-trial-semantics', module='HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate', path=str(p), sha256=sha(p), roots=[NS + '.first_node'], label='DLocalTrialTemplate01', pins=[dict(path=str(F / 'LOCAL-TRIAL-PARAMETER-MAP-v1.json'), sha256=sha(F / 'LOCAL-TRIAL-PARAMETER-MAP-v1.json'))])]
    for b, start in enumerate(range(1, N, 20), 1):
        end = min(N, start + 20)
        name = f'LocalTrialEvaluationBlock{b:02d}'
        p = W / (name + '.lean')
        assert not p.exists()
        prev = 'LocalTrialTemplate' if start == 1 else f'LocalTrialEvaluationBlock{b - 1:02d}'
        s = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.' + prev, 'public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateCompilerPrimitives', '@[expose] public section', 'namespace ' + NS, 'open HlawkaSchatten.BelowExponent.Vertex', 'open HlawkaSchatten.AboveExponent.Checks', 'open RationalInterval ArithmeticGraph SourceTemplate']
        for k in range(start + 1, end + 1):
            previous = 'first_node' if k == 2 else f'prefix_{k - 1}'
            s += ['set_option maxRecDepth 65536 in', 'set_option maxHeartbeats 0 in', f'theorem prefix_{k} (B : Fin 257 → RatBounds) (P : Parameters) :', f'    evalGraph [] ((skeleton B P).take {k}) = some ' + vals(k) + ' := by', f'  have hs : (skeleton B P).take {k} = (skeleton B P).take {k - 1} ++', f'      [(skeleton B P).getD {k - 1} ⟨.rational 0, ⟨0,0⟩⟩] := by rfl', f'  rw [hs, source_evalGraph_append, {previous} B P]', '  rfl']
        roots = [NS + f'.prefix_{end}']
        if end == N:
            s += ['set_option maxRecDepth 65536 in', 'set_option maxHeartbeats 0 in', 'theorem eval_mode (mode : Mode) (B : Fin 257 → RatBounds) (P : Parameters) :', '    evalGraph [] ((skeleton B P).take mode.size) = some ((values B P).take mode.size) := by', '  cases mode with', '  | short => simpa only [Mode.size, values, List.take_succ_cons, List.take_zero] using prefix_140 B P', '  | medium => simpa only [Mode.size, values, List.take_succ_cons, List.take_zero] using prefix_151 B P', '  | full => simpa only [Mode.size, values, List.take_succ_cons, List.take_zero] using prefix_257 B P']
            roots.append(NS + '.eval_mode')
        s.append('end ' + NS)
        p.write_text('\n'.join(s) + '\n')
        specs.append(dict(j=544, kind='local-trial-semantics', module='HlawkaSchatten.AboveExponent.Checks.' + name, path=str(p), sha256=sha(p), roots=roots, label=f'DLocalTrialEvalBlock{b:02d}_01', pins=[]))
    out = F / 'LOCAL-TRIAL-SEMANTIC-SOURCES-v1.json'
    assert not out.exists()
    out.write_text(json.dumps(dict(modules=specs, scope='source only; same257 operations and all46 exact rational couplings; original prefix modes retained'), indent=2) + '\n')
    print(len(specs), sha(out))
if __name__ == '__main__':
    raise SystemExit('Use the controlled scratch reproduction driver, not this constructor directly')
