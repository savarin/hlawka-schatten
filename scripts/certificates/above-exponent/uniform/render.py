"""Pure original witness-to-source rules with already-reviewed lexical/API repairs.

No outside code, producer metadata, live production paths or old five large proofs.
The uniform main job splits the freshly rendered UpCw source into six files.
"""
from fractions import Fraction as Q
from pathlib import Path
import arithmetic as core
PREFIX = 'HlawkaSchatten.AboveExponent.Uniform'
BASE = Path('HlawkaSchatten/AboveExponent/Uniform')
DATA = BASE / 'Data'
TARGET = BASE / 'Certificates/Power'

def decode(x):
    if isinstance(x, str):
        return Q(x)
    if isinstance(x, list):
        return [decode(y) for y in x]
    if isinstance(x, dict):
        return {k: decode(v) for k, v in x.items()}
    return x

class Expression:

    def __init__(self, text, value):
        self.text = text
        self.value = value

def render_power_data(family, raw):
    powers = decode(family['powers'])
    profiles = decode(family['profiles'])
    assert len(powers) == len(raw) == 27

    def literal(xs):
        xs = list(map(Q, xs))
        return Expression(core.listlean(xs), xs)

    def binary(name, function, a, b):
        return Expression(f'{name} ({a.text}) ({b.text})', function(a.value, b.value))

    def add(a, b):
        return binary('addCoefficients', core.add, a, b)

    def sub(a, b):
        return binary('subtractCoefficients', core.sub, a, b)

    def mul(a, b):
        return binary('multiplyCoefficients', core.mul, a, b)

    def scale(a, q):
        return Expression(f'scaleCoefficients {core.qlean(q)} ({a.text})', core.scale(a.value, q))

    def cheby(raw_coefficients, denominator, start):
        cs = [Q(q, denominator) for q in raw_coefficients]
        return Expression(f'chebyshevSumCoefficientsFrom {start} {core.listlean(cs)}', core.from_cheby(cs, start))
    header = '/-\nCopyright (c) 2026. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n'
    parts = [header, f'public import {PREFIX}.Analysis.ChebyshevCoefficients\n', '/-! Canonical two-row expressions and the authored rational power proposals. -/\n', '@[expose] public section\n', f'namespace {PREFIX}.Data\n', 'inductive PowerTag where\n']
    for name in raw:
        parts.append('  | ' + core.tag(name) + '\n')
    parts.append('  deriving DecidableEq\n\nnamespace Rows\n')
    row_expressions = {}

    def define_row(name, expression):
        parts.append(f'def {name} : List ℚ := {expression.text}\n')
        ref = Expression('Rows.' + name, expression.value)
        row_expressions[name] = ref
        return ref
    for row in ['lo', 'up']:
        p = define_row(row + 'P', literal(profiles[row]['p']))
        s = define_row(row + 'S', sub(p, literal([1])))
        beta = define_row(row + 'Beta', sub(p, literal([2])))
        coeffs = [33493, 31229, -2394, -28, 64] if row == 'lo' else [105534, 31748, -8924, 1984, -427, 87]
        r0 = define_row(row + 'R0', cheby(coeffs, 10 ** 6, 0))
        width = Q(27, 20000) if row == 'lo' else Q(9, 20000)
        b = define_row(row + 'B', add(r0, literal([width])))
        l = define_row(row + 'L', sub(r0, literal([width])))
        tl = define_row(row + 'TL', sub(literal([1]), scale(b, 2)))
        th = define_row(row + 'TH', sub(literal([1]), scale(l, 2)))
        define_row(row + 'HPlus', add(literal([1]), scale(b, 2)))
        if row == 'lo':
            define_row(row + 'V', literal([Q(33, 125)]))
            define_row(row + 'Z', literal([Q(129, 25)]))
            define_row(row + 'MD', literal([Q(293, 1000)]))
            define_row(row + 'MO', add(literal([Q(147, 500)]), scale(sub(p, literal([Q(271, 100)])), Q(67, 500))))
            define_row(row + 'MW', literal([Q(29, 100)]))
        else:
            define_row(row + 'V', sub(literal([Q(11, 40)]), scale(sub(p, literal([3])), Q(39, 1000))))
            define_row(row + 'Z', add(literal([Q(11, 2)]), sub(p, literal([3]))))
            define_row(row + 'MD', literal([Q(237, 1000)]))
            define_row(row + 'MO', add(literal([Q(159, 500)]), scale(sub(p, literal([3])), Q(23, 200))))
            define_row(row + 'MW', sub(literal([Q(251, 1000)]), scale(sub(p, literal([3])), Q(23, 500))))
        for key, var in [('p', p), ('s', s), ('beta', beta), ('r0', r0), ('b', b), ('l', l), ('tl', tl), ('th', th)]:
            assert var.value == profiles[row][key], (row, key)
    parts.append('end Rows\n\n')
    functions = {}
    for fname, index, denominator, start in [('approximationCoefficients', 0, 10 ** 9, 0), ('baseLogCoefficients', 1, 10 ** 10, 1), ('approximationLogCoefficients', 2, 10 ** 10, 1)]:
        parts.append(f'def {fname} : PowerTag → List ℚ\n')
        functions[fname] = {}
        for name, lists in raw.items():
            expr = cheby(lists[index], denominator, start)
            parts.append(f'  | .{core.tag(name)} => {expr.text}\n')
            functions[fname][name] = Expression(f'{fname} .{core.tag(name)}', expr.value)
        parts.append('\n')
    for fname, key in [('errorConstant', 'error'), ('upperMultiplier', 'upperMultiplier')]:
        parts.append(f'def {fname} : PowerTag → ℚ\n')
        for name in raw:
            parts.append(f'  | .{core.tag(name)} => {core.qlean(powers[name][key])}\n')
        parts.append('\n')
    parts.append('def lowerCoefficients (t : PowerTag) : List ℚ :=\n  scaleCoefficients (1-errorConstant t) (approximationCoefficients t)\ndef upperCoefficients (t : PowerTag) : List ℚ :=\n  scaleCoefficients (upperMultiplier t) (approximationCoefficients t)\n\n')

    def lower(name):
        return Expression(f'lowerCoefficients .{core.tag(name)}', core.scale(powers[name]['approximation']['coefficients'], 1 - powers[name]['error']))

    def upper(name):
        return Expression(f'upperCoefficients .{core.tag(name)}', core.scale(powers[name]['approximation']['coefficients'], powers[name]['upperMultiplier']))
    bases = {}
    nums = {}
    dens = {}
    for name in raw:
        row, key = name.split('.')
        p, s, beta, b, l, tl, th = [row_expressions[row + k] for k in ['P', 'S', 'Beta', 'B', 'L', 'TL', 'TH']]
        one = literal([1])
        if key in ['Rlo', 'Rhi', 'rBeta']:
            base = l if key == 'Rlo' else b
            numerator = beta if key == 'rBeta' else s
            denominator = one
        elif key in ['Tlo', 'Thi']:
            base = tl if key == 'Tlo' else th
            numerator = s
            denominator = one
        elif key in ['Wlo', 'Whi']:
            pair = mul(tl, lower(row + '.Tlo')) if key == 'Wlo' else mul(th, upper(row + '.Thi'))
            base = scale(add(literal([2]), pair), Q(1, 3))
            numerator = s
            denominator = p
        elif key in ['three', 'two']:
            base = literal([3 if key == 'three' else 2])
            numerator = one
            denominator = p
        elif key in ['Q', 'V', 'A']:
            base = literal([{'Q': Q(3, 10), 'V': Q(17, 25), 'A': Q(7, 10)}[key]])
            numerator = p
            denominator = one
        elif key in ['bQ', 'bV', 'bA']:
            base = sub(one, upper(row + '.' + key[1:]))
            numerator = one
            denominator = p
        elif key in ['base', 'qBeta']:
            base = literal([Q(13, 100) if key == 'base' else Q(61, 200)])
            numerator = beta
            denominator = one
        else:
            raise AssertionError(name)
        assert base.value == powers[name]['base']['coefficients'], (name, 'base expression')
        assert numerator.value == powers[name]['numerator'], (name, 'numerator expression')
        assert denominator.value == powers[name]['denominator'], (name, 'denominator expression')
        assert functions['approximationCoefficients'][name].value == powers[name]['approximation']['coefficients']
        assert functions['baseLogCoefficients'][name].value == powers[name]['base']['rawLogCoefficients']
        assert functions['approximationLogCoefficients'][name].value == powers[name]['approximation']['rawLogCoefficients']
        bases[name] = base
        nums[name] = numerator
        dens[name] = denominator
    for fname, mapping in [('baseCoefficients', bases), ('numeratorCoefficients', nums), ('denominatorCoefficients', dens)]:
        parts.append(f'def {fname} : PowerTag → List ℚ\n')
        for name in raw:
            parts.append(f'  | .{core.tag(name)} => {mapping[name].text}\n')
        parts.append('\n')
    parts.append(f'end {PREFIX}.Data\n')
    files = {DATA / 'PowerDefinitions.lean': ''.join(parts)}
    case_manifest = []
    for name in raw:
        d = powers[name]
        t = core.tag(name)
        module_name = core.filetag(name)
        body = [header, f'public import {PREFIX}.Analysis.PowerData\n', f'public import {PREFIX}.Data.PowerDefinitions\n', '/-! One complete authored power witness; finite checks and lower bounds are separate obligations. -/\n', '@[expose] public section\n', f'namespace {PREFIX}.Data.Powers.{module_name}\n', 'def data : PowerApproxData where\n', '  base := ' + core.log_literal(d['base'], f'baseCoefficients .{t}', f'baseLogCoefficients .{t}', '    ') + '\n', '  approximation := ' + core.log_literal(d['approximation'], f'approximationCoefficients .{t}', f'approximationLogCoefficients .{t}', '    ') + '\n', f'  numerator := numeratorCoefficients .{t}\n', f'  denominator := denominatorCoefficients .{t}\n']
        for key in ['numeratorChebyshev', 'denominatorChebyshev', 'signedResidualChebyshev', 'denominatorLower', 'numeratorMagnitude', 'denominatorMagnitude', 'signedResidualBound']:
            body.append('  ' + key + ' := ' + (core.listlean(d[key]) if isinstance(d[key], list) else core.qlean(d[key])) + '\n')
        body.append(f'  error := errorConstant .{t}\n  upperMultiplier := upperMultiplier .{t}\n')
        body.append(f'end {PREFIX}.Data.Powers.{module_name}\n')
        path = DATA / 'Powers' / (module_name + '.lean')
        files[path] = ''.join(body)
        case_manifest.append(dict(tag=name, module=f'{PREFIX}.Data.Powers.{module_name}', exported_data=f'{PREFIX}.Data.Powers.{module_name}.data', source=str(path), base_expression=bases[name].text, numerator_expression=nums[name].text, denominator_expression=dens[name].text))
    assert len(files) == 28
    return (files, case_manifest)

def render_power_certificates(family, source_cases):
    powers = decode(family['powers'])
    header = '/-\nCopyright (c) 2026. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n'
    settings = 'set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n'
    anchor_fields = ['argument_pos', 'reduced_lower', 'reduced_upper', 'lower_paid', 'upper_paid']
    log_fields = ['midpoint', 'lower_pos', 'error_nonneg', 'residual_nonneg', 'residual_identity', 'residual_norm', 'center_lower', 'center_upper', 'error_paid']
    power_fields = ['denominator_pos', 'numerator_identity', 'denominator_identity', 'numerator_norm', 'denominator_norm', 'residual_nonneg', 'residual_identity', 'residual_norm', 'error_nonneg', 'error_upper', 'error_paid', 'upper_paid']
    files = {}
    cases = []
    for case in source_cases:
        name = case['tag']
        tag = core.tag(name)
        short = core.filetag(name)
        d = powers[name]
        ns = f'{PREFIX}.Certificates.Power.{short}'
        opening = f'namespace {ns}\nopen Data.Powers.{short} (data)\n' + settings
        checks = [header, f"public import {case['module']}\n", '/-! Every concrete finite field is proved explicitly by the kernel. -/\n', '@[expose] public section\n', opening]
        for part in ['base', 'approximation']:
            checks.append(f'theorem {part}_anchor_checks : data.{part}.anchor.Checks := by\n  exact {{\n')
            for field in anchor_fields:
                checks.append(f'    {field} := by decide +kernel\n')
            checks.append('  }\n')
            checks.append(f'theorem {part}_checks : data.{part}.Checks := by\n  exact {{\n    anchor := {part}_anchor_checks\n')
            for field in log_fields:
                checks.append(f'    {field} := by decide +kernel\n')
            checks.append('  }\n')
        checks.append('theorem checks : data.Checks := by\n  exact {\n    base := base_checks\n    approximation := approximation_checks\n')
        for field in power_fields:
            checks.append(f'    {field} := by decide +kernel\n')
        checks.append(f'  }}\nend {ns}\n')
        checks_path = TARGET / (short + 'Checks.lean')
        files[checks_path] = ''.join(checks)
        bounds = [header, f"public import {case['module']}\n", f'public import {PREFIX}.Polynomial.CoefficientArithmetic\n', f'public import {PREFIX}.Analysis.SharedEvaluation\n', '/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/\n', '@[expose] public section\n', opening, 'open PolynomialBernstein PolynomialCoefficientArithmetic\n']
        bound_entries = []
        for key, cs, coefficients, lower in [('base', d['base']['coefficients'], 'data.base.coefficients', 'data.base.lower'), ('approximation', d['approximation']['coefficients'], 'data.approximation.coefficients', 'data.approximation.lower'), ('denominator', d['denominator'], 'data.denominator', 'data.denominatorLower')]:
            bs = core.bernstein(cs)
            n = len(bs) - 1
            assert n >= 0 and len(cs) == n + 1, (name, key, 'exact list-length obligation')
            bound_entries.append(dict(field=key, degree=n, coefficient_count=n + 1, minimum=str(min(bs))))
            bounds.append(f'def {key}BernsteinList : List ℚ := {core.listlean(bs)}\n')
            bounds.append(f'def {key}Coefficient (i : Fin {n + 1}) : ℚ := {key}BernsteinList[i.val]?.getD 0\n')
            bounds.append(f'theorem {key}_identity : ofPowerCoeffs {coefficients} =\n    PolynomialBernstein.bernsteinPolynomial {n} {key}Coefficient := by\n  rw [← polynomial_bernstein_from_ofFn_self {n} {key}Coefficient,\n    ← of_bernstein_from {n} 0 (List.ofFn {key}Coefficient)]\n  congr 1\n  decide +kernel\n')
            bounds.append(f'theorem {key}_coefficient_bounds : ∀ i : Fin {n + 1},\n    {lower} ≤ {key}Coefficient i := by decide +kernel\n')
            bounds.append(f'theorem {key}_lower : PolynomialLowerBound {coefficients} {lower} := by\n  intro x hx\n  have h := PolynomialBernstein.eval_lower_bound {coefficients} {n} {key}Coefficient {lower} {key}_identity {key}_coefficient_bounds hx\n  simpa only [sharedEvaluation_eq_analysisValue] using h\n')
        bounds.append(f'end {ns}\n')
        bounds_path = TARGET / (short + 'Bounds.lean')
        files[bounds_path] = ''.join(bounds)
        final = [header, f'public import {PREFIX}.Certificates.Power.{short}Checks\n', f'public import {PREFIX}.Certificates.Power.{short}Bounds\n', f'public import {PREFIX}.Analysis.PowerSoundness\n', '/-! Actual authored power enclosure. The public root assumes only its closed interval. -/\n', '@[expose] public section\n', opening, 'theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :\n', f'    (1-(Data.errorConstant .{tag} : ℝ))*analysisValue (Data.approximationCoefficients .{tag}) x ≤\n', f'      analysisValue (Data.baseCoefficients .{tag}) x ^\n', f'        (analysisValue (Data.numeratorCoefficients .{tag}) x /\n', f'          analysisValue (Data.denominatorCoefficients .{tag}) x) ∧\n', f'    analysisValue (Data.baseCoefficients .{tag}) x ^\n', f'        (analysisValue (Data.numeratorCoefficients .{tag}) x /\n', f'          analysisValue (Data.denominatorCoefficients .{tag}) x) ≤\n', f'      (Data.upperMultiplier .{tag} : ℝ)*analysisValue (Data.approximationCoefficients .{tag}) x := by\n', '  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx\n', f'end {ns}\n']
        final_path = TARGET / (short + '.lean')
        files[final_path] = ''.join(final)
        cases.append(dict(tag=name, checks_module=f'{PREFIX}.Certificates.Power.{short}Checks', bounds_module=f'{PREFIX}.Certificates.Power.{short}Bounds', enclosure_module=f'{PREFIX}.Certificates.Power.{short}', actual_root=ns + '.enclosure', finite_leaf_count=2 * len(anchor_fields) + 2 * len(log_fields) + len(power_fields), quantitative_bounds=bound_entries))
    assert len(cases) == 27 and len(files) == 81
    assert sum((sum((b['coefficient_count'] for b in case['quantitative_bounds'])) for case in cases)) == 390
    for path, text in list(files.items()):
        if path.name.endswith('Bounds.lean'):
            before = '  congr 1\n  decide +kernel\n'
            assert text.count(before) == 3
            files[path] = text.replace(before, '  all_goals (congr 1)\n  all_goals (decide +kernel)\n')
    return files

def render_main_unsplit(family):
    header = '/-\nCopyright (c) 2026. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n'
    helper = BASE / 'Polynomial/PaddingComposition.lean'
    files = {}

    def tag(name):
        row, key = name.split('.')
        key = {'r+': 'rPositive', 'r-': 'rNegative', 'rMax': 'bracketMax', 'Rmax': 'powerMax'}.get(key, key)
        return row + key[0].upper() + key[1:]
    tags = {r['name']: tag(r['name']) for r in family['signs']}
    assert len(set(tags.values())) == 66
    data = [header, f'public import {PREFIX}.Data.PowerDefinitions\n', f'public import {PREFIX}.Polynomial.PaddingComposition\n', '/-! The literal whole-row formulas. Every power proposal uses the SAME affine variable. -/\n', '@[expose] public section\n', f'namespace {PREFIX}.Data\n', 'open PolynomialCoefficientArithmetic\nnamespace MainRows\n']
    for d in family['definitions']:
        data.append(f"def {d['name']} : List ℚ := {d['expression']}\n")
    data.append('end MainRows\ninductive MainSignTag where\n')
    data.extend((f"  | {tags[r['name']]}\n" for r in family['signs']))
    data.append('  deriving DecidableEq\n\ndef mainCoefficients : MainSignTag → List ℚ\n')
    data.extend((f"  | .{tags[r['name']]} => {r['expression']}\n" for r in family['signs']))
    data.append(f'end {PREFIX}.Data\n')
    files[BASE / 'Data/MainDefinitions.lean'] = ''.join(data)
    cases = []
    for r in family['signs']:
        name = r['name']
        if name in {'lo.largeQ', 'lo.largeV', 'up.largeQ', 'up.largeV', 'up.largeA'}:
            continue
        t = tags[name]
        short = t[0].upper() + t[1:]
        n = r['degree']
        ns = PREFIX + '.Certificates.Main.' + short
        restricted = name == 'up.largeA'
        checked = f'composeCoefficients (Data.mainCoefficients .{t}) [(8/25), (17/25)]' if restricted else f'Data.mainCoefficients .{t}'
        bs = list(map(Q, r['bernstein']))
        minimum = Q(r['minimum'])
        common = max(len(r['checked_coefficients']), n + 1)
        leftpad = common - len(r['checked_coefficients'])
        rightpad = common - (n + 1)
        text = [header, f'public import {PREFIX}.Data.MainDefinitions\n', f'public import {PREFIX}.Analysis.SharedEvaluation\n', '/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/\n', '@[expose] public section\n', f'namespace {ns}\n', 'open PolynomialBernstein PolynomialCoefficientArithmetic\n', 'set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n', f'def checkedCoefficients : List ℚ := {checked}\n', f'def bernsteinList : List ℚ := {core.listlean(bs)}\n', f'def coefficient (i : Fin {n + 1}) : ℚ := bernsteinList[i.val]?.getD 0\n', 'theorem identity_coefficients :\n', f'    checkedCoefficients ++ List.replicate {leftpad} (0 : ℚ) =\n', f'      bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient) ++\n', f'        List.replicate {rightpad} (0 : ℚ) := by decide +kernel\n', 'theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =\n', f'    PolynomialBernstein.bernsteinPolynomial {n} coefficient := by\n', f'  rw [← polynomial_bernstein_from_ofFn_self {n} coefficient,\n', f'    ← of_bernstein_from {n} 0 (List.ofFn coefficient)]\n', '  calc\n', f'    ofPowerCoeffs checkedCoefficients =\n', f'        ofPowerCoeffs (checkedCoefficients ++ List.replicate {leftpad} (0 : ℚ)) :=\n', f'      (of_append_zeros checkedCoefficients {leftpad}).symm\n', '    _ = ofPowerCoeffs\n', f'        (bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient) ++\n', f'          List.replicate {rightpad} (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients\n', f'    _ = ofPowerCoeffs (bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient)) :=\n', f'      of_append_zeros (bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient)) {rightpad}\n', f'theorem coefficient_bounds : ∀ i : Fin {n + 1},\n', f'    ({core.qlean(minimum)} : ℚ) ≤ coefficient i := by decide +kernel\n', 'theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :\n', f'    ({core.qlean(minimum)} : ℝ) ≤ analysisValue checkedCoefficients x := by\n', f'  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients {n} coefficient\n', f'    {core.qlean(minimum)} identity_polynomial coefficient_bounds hx\n', '  simpa only [sharedEvaluation_eq_analysisValue] using h\n']
        lo = '(8/25 : ℝ)' if restricted else '(0 : ℝ)'
        text.extend([f'theorem lower {{x : ℝ}} (hx : x ∈ Set.Icc {lo} 1) :\n', f'    ({core.qlean(minimum)} : ℝ) ≤ analysisValue (Data.mainCoefficients .{t}) x := by\n'])
        if restricted:
            text.extend(['  let y : ℝ := (25*x-8)/17\n', '  have hy : y ∈ Set.Icc (0 : ℝ) 1 := by\n', '    constructor <;> dsimp [y] <;> linarith [hx.1, hx.2]\n', '  have h := checked_lower hy\n', '  dsimp only [checkedCoefficients] at h\n', '  rw [analysisValue_compose] at h\n', '  have he : analysisValue [(8/25), (17/25)] y = x := by\n', '    dsimp [analysisValue, y]\n    norm_num\n    ring\n', '  rw [he] at h\n  exact h\n'])
        else:
            text.append('  exact checked_lower hx\n')
        text.extend([f'theorem positive {{x : ℝ}} (hx : x ∈ Set.Icc {lo} 1) :\n', f'    0 < analysisValue (Data.mainCoefficients .{t}) x :=\n', f'  lt_of_lt_of_le (by norm_num : (0 : ℝ) < {core.qlean(minimum)}) (lower hx)\n', f'end {ns}\n'])
        path = BASE / 'Certificates/Main' / (short + '.lean')
        files[path] = ''.join(text)
        cases.append(dict(name=name, tag=t, module=ns, degree=n, minimum=str(minimum), domain=r['domain'], identity_left_zero_padding=leftpad, identity_right_zero_padding=rightpad, lower_root=ns + '.lower', positive_root=ns + '.positive'))
    assert len(files) == 62
    for path, text in list(files.items()):
        if path.name == 'MainDefinitions.lean':
            assert text.count('scaleCoefficients -1 ') == 2
            files[path] = text.replace('scaleCoefficients -1 ', 'scaleCoefficients (-1) ')
        else:
            before = 'simpa only [sharedEvaluation_eq_analysisValue] using h'
            assert text.count(before) == 1
            files[path] = text.replace(before, 'simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h')
    return files

def render_pair_factors(family):
    header = '/-\nCopyright (c) 2026. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n'

    def case_tag(name):
        row, key = name.split('.')
        return row + key

    def sign_tag(row):
        suffix = {'A1-full': 'A1Full', 'A1-restricted': 'A1Restricted', 'WE-A1': 'First', '4vA2-zBTW2': 'Second'}[row['kind']]
        return row['row'] + row['endpoint'] + suffix
    data = [header, f'public import {PREFIX}.Data.MainDefinitions\n', '/-! Literal reviewed quadratic witnesses; SAME original variable and unchanged pair inputs. -/\n', '@[expose] public section\n', f'namespace {PREFIX}.Data.PairSplit\n', 'inductive CaseTag where\n']
    data.extend(('  | ' + case_tag(c['name']) + '\n' for c in family['cases']))
    data.append('  deriving DecidableEq\n')
    data.append('def wCoefficients : CaseTag → List ℚ\n')
    data.extend((f"  | .{case_tag(c['name'])} => {core.listlean(list(map(Q, c['W'])))}\n" for c in family['cases']))
    for field, suffix in [('a1Coefficients', 'A1'), ('a2Coefficients', 'A2'), ('eCoefficients', 'E')]:
        data.append(f'def {field} : CaseTag → List ℚ\n')
        for c in family['cases']:
            row, key = c['name'].split('.')
            data.append(f"  | .{case_tag(c['name'])} => MainRows.{row}Pair{key}{suffix}\n")
    for field, suffix in [('vCoefficients', 'V'), ('zCoefficients', 'Z')]:
        data.append(f'def {field} : CaseTag → List ℚ\n')
        for c in family['cases']:
            row, _ = c['name'].split('.')
            data.append(f"  | .{case_tag(c['name'])} => MainRows.{row}{suffix}\n")
    data.append('def bCoefficients : CaseTag → List ℚ\n')
    for c in family['cases']:
        row, key = c['name'].split('.')
        data.append(f"  | .{case_tag(c['name'])} => Data.lowerCoefficients .{row}B{key}\n")
    data.append('def endpoint : CaseTag → ℚ\n')
    data.extend((f"  | .{case_tag(c['name'])} => {core.qlean(Q(c['T']))}\n" for c in family['cases']))
    data.append('def firstCoefficients (c : CaseTag) : List ℚ :=\n  subtractCoefficients (multiplyCoefficients (wCoefficients c) (eCoefficients c)) (a1Coefficients c)\ndef secondCoefficients (c : CaseTag) : List ℚ :=\n  subtractCoefficients (scaleCoefficients 4 (multiplyCoefficients (vCoefficients c) (a2Coefficients c)))\n    (scaleCoefficients (endpoint c) (multiplyCoefficients\n      (multiplyCoefficients (zCoefficients c) (bCoefficients c))\n      (multiplyCoefficients (wCoefficients c) (wCoefficients c))))\ninductive SignTag where\n')
    data.extend(('  | ' + sign_tag(r) + '\n' for r in family['rows']))
    data.append('  deriving DecidableEq\ndef coefficients : SignTag → List ℚ\n')
    for r in family['rows']:
        function = 'a1Coefficients' if r['kind'].startswith('A1-') else 'firstCoefficients' if r['kind'] == 'WE-A1' else 'secondCoefficients'
        data.append(f"  | .{sign_tag(r)} => {function} .{case_tag(r['row'] + '.' + r['endpoint'])}\n")
    data.append(f'end {PREFIX}.Data.PairSplit\n')
    files = {BASE / 'Data/PairSplitDefinitions.lean': ''.join(data)}
    cases = []
    for r in family['rows']:
        tag = sign_tag(r)
        short = tag[0].upper() + tag[1:]
        ns = PREFIX + '.Certificates.PairSplit.' + short
        restricted = r['domain'][0] != '0'
        n = r['degree']
        minimum = Q(r['minimum'])
        common = max(len(r['checked_coefficients']), n + 1)
        leftpad = common - len(r['checked_coefficients'])
        rightpad = common - (n + 1)
        checked = f'Data.PairSplit.coefficients .{tag}'
        if restricted:
            checked = f'composeCoefficients ({checked}) [(8/25), (17/25)]'
        text = [header, f'public import {PREFIX}.Data.PairSplitDefinitions\n', f'public import {PREFIX}.Analysis.SharedEvaluation\n', '/-! Exact low-degree factor certificate; no final-product coefficient expansion. -/\n', '@[expose] public section\n', f'namespace {ns}\n', 'open PolynomialBernstein PolynomialCoefficientArithmetic\n', 'set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n', f'def checkedCoefficients : List ℚ := {checked}\n', f"def bernsteinList : List ℚ := {core.listlean(list(map(Q, r['bernstein'])))}\n", f'def coefficient (i : Fin {n + 1}) : ℚ := bernsteinList[i.val]?.getD 0\n', 'theorem identity_coefficients :\n', f'    checkedCoefficients ++ List.replicate {leftpad} (0 : ℚ) =\n', f'      bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient) ++\n', f'        List.replicate {rightpad} (0 : ℚ) := by decide +kernel\n', 'theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =\n', f'    PolynomialBernstein.bernsteinPolynomial {n} coefficient := by\n', f'  rw [← polynomial_bernstein_from_ofFn_self {n} coefficient,\n', f'    ← of_bernstein_from {n} 0 (List.ofFn coefficient)]\n', '  calc\n', '    ofPowerCoeffs checkedCoefficients =\n', f'        ofPowerCoeffs (checkedCoefficients ++ List.replicate {leftpad} (0 : ℚ)) :=\n', f'      (of_append_zeros checkedCoefficients {leftpad}).symm\n', '    _ = ofPowerCoeffs\n', f'        (bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient) ++\n', f'          List.replicate {rightpad} (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients\n', f'    _ = ofPowerCoeffs (bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient)) :=\n', f'      of_append_zeros (bernsteinCoefficientsFrom {n} 0 (List.ofFn coefficient)) {rightpad}\n', f'theorem coefficient_bounds : ∀ i : Fin {n + 1},\n', f'    ({core.qlean(minimum)} : ℚ) ≤ coefficient i := by decide +kernel\n', 'theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :\n', f'    (({core.qlean(minimum)} : ℚ) : ℝ) ≤ analysisValue checkedCoefficients x := by\n', f'  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients {n} coefficient\n', f'    {core.qlean(minimum)} identity_polynomial coefficient_bounds hx\n', '  simpa only [sharedEvaluation_eq_analysisValue] using h\n']
        lo = '(8/25 : ℝ)' if restricted else '(0 : ℝ)'
        text.extend([f'theorem lower {{x : ℝ}} (hx : x ∈ Set.Icc {lo} 1) :\n', f'    (({core.qlean(minimum)} : ℚ) : ℝ) ≤ analysisValue (Data.PairSplit.coefficients .{tag}) x := by\n'])
        if restricted:
            text.extend(['  let y : ℝ := (25*x-8)/17\n', '  have hy : y ∈ Set.Icc (0 : ℝ) 1 := by\n', '    constructor <;> dsimp [y] <;> linarith [hx.1, hx.2]\n', '  have h := checked_lower hy\n  dsimp only [checkedCoefficients] at h\n', '  rw [analysisValue_compose] at h\n', '  have he : analysisValue [(8/25), (17/25)] y = x := by\n', '    dsimp [analysisValue, y]\n    norm_num\n    ring\n', '  rw [he] at h\n  exact h\n'])
        else:
            text.append('  exact checked_lower hx\n')
        text.extend([f'theorem positive {{x : ℝ}} (hx : x ∈ Set.Icc {lo} 1) :\n', f'    0 < analysisValue (Data.PairSplit.coefficients .{tag}) x :=\n', f'  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (({core.qlean(minimum)} : ℚ) : ℝ)) (lower hx)\n', f'end {ns}\n'])
        p = BASE / 'Certificates/PairSplit' / (short + '.lean')
        files[p] = ''.join(text)
        cases.append(dict(name=r['name'], module=ns, degree=n, domain=r['domain'], minimum=str(minimum), left_zero_padding=leftpad, right_zero_padding=rightpad, root=ns + '.positive'))
    assert len(files) == 17
    return files
