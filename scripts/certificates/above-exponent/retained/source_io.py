"""Portable source-only output primitives; no retired certificate dependency."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREFIX = Path('HlawkaSchatten/AboveExponent/Checks')


def write(output, name, text):
    relative = PREFIX / name
    assert not relative.is_absolute() and '..' not in relative.parts
    assert relative.suffix == '.lean' and '.env' not in relative.parts
    target = Path(output) / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open('x', encoding='utf8', newline='\n') as stream:
        stream.write(text)


def new_output(output):
    output = Path(output).resolve()
    assert not output.exists(), 'scratch output already exists'
    output.mkdir(parents=True)
    return output
