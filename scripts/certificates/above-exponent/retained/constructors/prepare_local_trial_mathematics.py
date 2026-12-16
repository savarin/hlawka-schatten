"""Explicit615-point norm, coordinate and signed-test identities; all quantities stay jointly coupled."""
from pathlib import Path
import json, hashlib
F = None
W = None

def main():
    nodes = json.loads((F / 'local-run1/trial544.json').read_text())['nodes']
    p = W / 'LocalTrialMathematicsV2.lean'
    assert not p.exists()
    ns = 'HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate'
    s = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate', 'public import Mathlib.Tactic.Ring', '/-! Actual endpoint norms, coordinates and all four signed tests from the original local-trial graph. -/', '@[expose] public section', 'namespace ' + ns, 'open HlawkaSchatten.BelowExponent.Vertex', 'open HlawkaSchatten.AboveExponent.Checks', 'open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures', 'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0', 'def lo (B : Fin 257 → RatBounds) (i : Fin 257) : ℝ := (B i).lo', 'def hi (B : Fin 257 → RatBounds) (i : Fin 257) : ℝ := (B i).hi', 'noncomputable def gammaLo (B : Fin 257 → RatBounds) : ℝ := lo B 4 / 3', 'noncomputable def gammaHi (B : Fin 257 → RatBounds) : ℝ := hi B 12 / 3', 'noncomputable def lowerLine (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=\n  (2-(P.l:ℝ))*(lo B 26+lo B 79*((P.B:ℝ)-(P.A:ℝ)))+\n    (P.l:ℝ)*gammaLo B*(2-(P.B:ℝ))-2*hi B 68', 'noncomputable def leftSlope (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=\n  (P.l:ℝ)*gammaLo B-(2-(P.l:ℝ))*hi B 90-2*hi B 112', 'noncomputable def upperValue (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=\n  2*lo B 53-(2-(P.u:ℝ))*hi B 38-(P.u:ℝ)*gammaHi B*(2-(P.A:ℝ))', 'noncomputable def rightSlope (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=\n  (2-(P.u:ℝ))*lo B 214+2*lo B 236-(P.u:ℝ)*gammaHi B']
    A = '(P.A:ℝ)'
    BB = '(P.B:ℝ)'
    e = '(P.e:ℝ)'
    E = '(P.E:ℝ)'
    za = f'((1-{A})/2)'
    zb = f'((1-{BB})/2)'
    goals = [(4, f'(3:ℝ)^(1/{E})'), (7, 'gammaLo B'), (12, f'(3:ℝ)^(1/{e})'), (15, 'gammaHi B'), (26, f'trialNorm 2 1 {A} {E}'), (38, f'trialNorm 2 1 {A} {e}'), (53, f'trialNorm 1 2 {za} {E}'), (68, f'trialNorm 1 2 {za} {e}'), (79, f'({A}/hi B 38)^({E}-1)'), (90, f'({A}/lo B 26)^({e}-1)'), (101, f'({za}/hi B 68)^({E}-1)'), (112, f'({za}/lo B 53)^({e}-1)'), (131, 'lowerLine B P'), (139, 'leftSlope B P'), (150, 'upperValue B P'), (161, f'trialNorm 2 1 {BB} {E}'), (173, f'trialNorm 2 1 {BB} {e}'), (188, f'trialNorm 1 2 {zb} {E}'), (203, f'trialNorm 1 2 {zb} {e}'), (214, f'({BB}/hi B 173)^({E}-1)'), (225, f'({BB}/lo B 161)^({e}-1)'), (236, f'({zb}/hi B 203)^({E}-1)'), (247, f'({zb}/lo B 188)^({e}-1)'), (256, 'rightSlope B P')]

    def deps(i):
        n = nodes[i]
        op, a = (n['operation'], n['arguments'])
        inds = []
        if op in ['copy', 'negate', 'square', 'natPower', 'rootHalf']:
            inds = [a[0]]
        elif op in ['add', 'sub', 'mul', 'divide', 'minimum', 'maximum', 'realPower']:
            inds = a[:2]
        return {i}.union(*(deps(k) for k in inds))
    for i, g in goals:
        ds = ', '.join(('v' + str(k) for k in sorted(deps(i), reverse=True)))
        s += [f'theorem model_{i} (B : Fin 257 → RatBounds) (P : Parameters) :', f'    v{i} B P = {g} := by', f'  norm_num [{ds}, trialNorm, lo, hi, gammaLo, gammaHi, lowerLine, leftSlope, upperValue, rightSlope,', '    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp']
    s.append('end ' + ns)
    p.write_text('\n'.join(s) + '\n')
    out = F / 'LOCAL-TRIAL-MATHEMATICS-SOURCE-v1.json'
    out.write_text(json.dumps(dict(path=str(p), sha256=hashlib.sha256(p.read_bytes()).hexdigest(), roots=[ns + '.model_' + str(i) for i, _ in goals]), indent=2) + '\n')
    print(len(goals), hashlib.sha256(p.read_bytes()).hexdigest())
if __name__ == '__main__':
    raise SystemExit('Use the controlled scratch reproduction driver, not this constructor directly')
