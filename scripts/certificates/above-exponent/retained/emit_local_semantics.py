"""Reconstruct only the fifteen retained local semantic modules from frozen DATA.

The two packaged pure constructors neither read nor copy an archived Lean proof.
The original checked index214 repair and final V2 output name are in the constructor.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
from source_io import HERE, new_output


def checked(item):
    relative = Path(item['path'])
    assert not relative.is_absolute() and '..' not in relative.parts and '.env' not in relative.parts
    path = HERE / relative
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == item['sha256']
    if 'bytes' in item:
        assert len(data) == item['bytes']
    return data


def emit(output):
    output = new_output(output)
    checks = output / 'HlawkaSchatten/AboveExponent/Checks'
    checks.mkdir(parents=True)
    pins = json.loads((HERE / 'local-semantic-inputs.json').read_text())
    trial = checked(pins['trial'])
    assert json.loads(trial)['j'] == 544
    with tempfile.TemporaryDirectory(prefix='local-semantic-data-') as temp:
        data = Path(temp)
        (data / 'local-run1').mkdir()
        (data / 'local-run1/trial544.json').write_bytes(trial)
        (data / 'LOCAL-TRIAL-PARAMETER-MAP-v1.json').write_bytes(checked(pins['map']))
        for name in ['prepare_local_trial_template.py', 'prepare_local_trial_mathematics.py']:
            path = HERE / 'constructors' / name
            spec = importlib.util.spec_from_file_location('source_constructor_' + path.stem, path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            module.F, module.W = data, checks
            module.main()
    assert len(list(checks.glob('*.lean'))) == 15
    assert (checks / 'LocalTrialMathematicsV2.lean').is_file()
