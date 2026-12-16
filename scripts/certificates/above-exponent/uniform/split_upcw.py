"""Same reviewed UpCw split from FRESH numeric-template source, never archived Lean.
Generic ListBlocks is canonical authored source; this emits six numeric/finite-check files.
"""
from pathlib import Path
import hashlib

def split_upcw(s):
    assert hashlib.sha256(s.encode()).hexdigest() == 'cfe15f210271a2be925e8a6c9d9a21b3c4e237e7e5409280a423a51de8841557'
    relative = Path('HlawkaSchatten/AboveExponent/Uniform/Certificates/Main/UpCw.lean')
    copyright = s.split('module\n', 1)[0]
    namespace = 'HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw'
    prefix = 'HlawkaSchatten.AboveExponent.Uniform.'
    data_module = prefix + 'Certificates.MemorySplit.UpCw.Data'
    parts = {n: s.index('theorem ' + n) for n in ['identity_coefficients', 'identity_polynomial', 'coefficient_bounds', 'checked_lower']}
    defs_start = s.index('def checkedCoefficients')
    data_text = s[:parts['identity_coefficients']] + 'end ' + namespace + '\n'
    definition_block = s[defs_start:parts['identity_coefficients']]
    assert data_text[data_text.index('def checkedCoefficients'):data_text.index('\nend ')] == definition_block.rstrip('\n')

    def header(imports, doc):
        return copyright + 'module\n' + ''.join(('public import ' + m + '\n' for m in imports)) + '/-! ' + doc + ' -/\n@[expose] public section\nnamespace ' + namespace + '\nopen PolynomialBernstein PolynomialCoefficientArithmetic\n' + 'set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n'
    files = {}

    def stage(name, rel, text):
        relative = Path(rel)
        assert relative.suffix == '.lean' and (not relative.is_absolute()) and ('..' not in relative.parts)
        assert relative not in files
        files[relative] = text
    stage('Data.lean', data_module.replace('.', '/') + '.lean', data_text)
    rhs = '(bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient))'
    for i, (left, right) in enumerate([('checkedCoefficients.take 18', rhs + '.take 18'), ('(checkedCoefficients.drop 18).take 18', '(' + rhs + '.drop 18).take 18'), ('checkedCoefficients.drop 36', rhs + '.drop 36')]):
        text = header([data_module], 'One exact final coefficient identity block; the last checks the entire tail.')
        text += f'theorem identity_block{i} :\n    {left} =\n      {right} := by decide +kernel\n'
        text += 'end ' + namespace + '\n'
        stage(f'Identity{i}.lean', data_module.removesuffix('Data').replace('.', '/') + f'Identity{i}.lean', text)
    bounds = s[parts['coefficient_bounds']:parts['checked_lower']]
    stage('Bounds.lean', data_module.removesuffix('Data').replace('.', '/') + 'Bounds.lean', header([data_module], 'The original complete Fin54 lower bounds, with unchanged proof.') + bounds + 'end ' + namespace + '\n')
    new_imports = [prefix + 'Polynomial.ListBlocks', data_module] + [data_module.removesuffix('Data') + f'Identity{i}' for i in range(3)] + [data_module.removesuffix('Data') + 'Bounds']
    parent_prefix = s[:defs_start]
    old_imports = 'public import ' + prefix + 'Data.MainDefinitions\npublic import ' + prefix + 'Analysis.SharedEvaluation\n'
    assert parent_prefix.count(old_imports) == 1
    parent_prefix = parent_prefix.replace(old_imports, ''.join(('public import ' + x + '\n' for x in new_imports)))
    identity = s[parts['identity_coefficients']:parts['identity_polynomial']]
    assert identity.count(':= by decide +kernel') == 1
    identity = identity.replace(':= by decide +kernel', ' := by\n  have h := PolynomialListBlocks.eq_of_three_blocks\n    checkedCoefficients (bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient)) 18 18\n    identity_block0 identity_block1\n    (by simpa only [List.drop_drop] using identity_block2)\n  simpa only [List.replicate_zero, List.append_nil] using h'.lstrip())
    parent = parent_prefix + identity + s[parts['identity_polynomial']:parts['coefficient_bounds']] + s[parts['checked_lower']:]
    stage('UpCw.lean', str(relative), parent)
    assert len(files) == 6
    return files
