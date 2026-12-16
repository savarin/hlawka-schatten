"""Same exhaustive four-band construction; all24 cases/all49angles remain."""
from pathlib import Path
import re, hashlib

def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()

def render_heads(originals):
    outputs, records = ({}, [])
    family = Path('HlawkaSchatten/BelowExponent/G3HeadDepths')
    inputs = Path('scripts/certificates/below-exponent/source-inputs/G3HeadDepths')
    for band in range(4):
        original = family / f'Band{band}.lean'
        frozen = inputs / f'Band{band}.lean.txt'
        src = originals[band]
        assert 'module\n' in src and '.env' not in original.parts
        pattern = f'theorem headCornerChecksBand{band} : ([^\\n]+) := by\\s+decide \\+kernel'
        m = re.search(pattern, src)
        assert m and m.group(1) == f'∀ upper j, headPairOK {band} upper j'
        license = src[:src.index('module')].rstrip() + '\n\nmodule\n\n'
        prefix = f'HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band{band}'
        namespace = f'HlawkaSchatten.BelowExponent.G3HeadData.MemorySplit.Band{band}'
        cases = []
        for upper in [False, True]:
            for j in range(12):
                name = f'U{int(upper)}J{j:02d}'
                b = str(upper).lower()
                text = license + 'public import HlawkaSchatten.BelowExponent.G3HeadDataCore\n\n'
                text += '/-! One exact original head-band case; every angle and guard remains included. -/\n\n'
                text += 'public section\nnamespace ' + namespace + '.' + name + '\n\n'
                text += 'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\n'
                text += f'theorem checked : headPairOK {band} {b} ({j} : Fin 12) := by\n  decide +kernel\n\n'
                text += 'end ' + namespace + '.' + name + '\n'
                path = family / 'MemorySplit' / f'Band{band}' / (name + '.lean')
                outputs[path] = text
                cases.append({'upper': upper, 'j': j, 'angles': 49, 'path': str(path), 'sha256': sha(text)})
        assert {(q['upper'], q['j']) for q in cases} == {(b, j) for b in [False, True] for j in range(12)}
        parent = license + 'public import HlawkaSchatten.BelowExponent.G3HeadDataCore\n'
        parent += 'public import Mathlib.Tactic.FinCases\n'
        parent += ''.join(('public import ' + prefix + f'.U{int(b)}J{j:02d}\n' for b in [False, True] for j in range(12)))
        parent += '\n/-! Exhaustive finite assembly of every original Boolean/index case. -/\n\n'
        parent += 'set_option autoImplicit true\nset_option relaxedAutoImplicit true\n'
        parent += 'set_option linter.mathlibStandardSet false\n\npublic section\n\n'
        parent += 'namespace HlawkaSchatten.BelowExponent\nopen G3HeadData\n\n'
        parent += f'theorem headCornerChecksBand{band} : {m.group(1)} := by\n'
        parent += '  intro upper j\n  cases upper <;> fin_cases j\n'
        parent += ''.join((f'  · exact G3HeadData.MemorySplit.Band{band}.U{int(b)}J{j:02d}.checked\n' for b in [False, True] for j in range(12)))
        parent += '\nend HlawkaSchatten.BelowExponent\n'
        assert 'decide +kernel' not in parent
        outputs[original], outputs[frozen] = (parent, src)
        records.append({'band': band, 'original_statement': m.group(1), 'input': str(frozen), 'input_sha256': sha(src), 'all_cases': cases, 'angle_checks': 24 * 49, 'all_scalar_guards_retained': True})
    return outputs
