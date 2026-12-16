"""Original exact rational polynomial/witness rendering helpers; no runtime file access."""
from fractions import Fraction as Q
from math import comb

def add(a, b):
    return [(a[i] if i < len(a) else Q(0)) + (b[i] if i < len(b) else Q(0)) for i in range(max(len(a), len(b)))]

def scale(a, q):
    return [q * x for x in a]

def sub(a, b):
    return add(a, scale(b, Q(-1)))

def mul(a, b):
    if not a:
        return []
    out = [Q(0)] * (len(a) + max(1, len(b)) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

def derivative(a):
    return [(i + 1) * a[i + 1] for i in range(len(a) - 1)]

def value(a, x):
    out = Q(0)
    for q in reversed(a):
        out = q + x * out
    return out

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a

def from_cheby(cs, start=0):
    bases = [[Q(1)], [Q(-1), Q(2)]]
    for n in range(1, start + len(cs)):
        bases.append(sub(mul([Q(-2), Q(4)], bases[n]), bases[n - 1]))
    out = []
    for i in reversed(range(len(cs))):
        out = add(scale(bases[start + i], cs[i]), out)
    return out

def to_cheby(a):
    out = [Q(0)] * len(a)
    for j, q in enumerate(a):
        if j == 0:
            out[0] += q
            continue
        out[0] += q * Q(comb(2 * j, j), 4 ** j)
        for k in range(1, j + 1):
            out[k] += q * Q(2 * comb(2 * j, j - k), 4 ** j)
    assert from_cheby(out) == a
    return out

def coefficient_norm(a):
    return sum(map(abs, to_cheby(a)), Q(0))

def bernstein(a):
    a = trim(a)
    n = max(0, len(a) - 1)
    return [sum((a[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1)), Q(0)) for i in range(n + 1)]

def floor_at(q, digits):
    return Q(q.numerator * 10 ** digits // q.denominator, 10 ** digits)

def ceil_at(q, digits):
    return -floor_at(-q, digits)

def series13(q):
    return 2 * sum((q ** (2 * k + 1) / Q(2 * k + 1) for k in range(13)), Q(0))

def remainder13(q):
    return 2 * q ** 27 / (27 * (1 - q * q))

def anchor(argument):
    if argument <= 0:
        raise ValueError('positive point-log argument required')
    inverted = argument < 1
    reduced = 1 / argument if inverted else argument
    twos = 0
    while reduced > 2:
        reduced /= 2
        twos += 1
    assert 1 <= reduced <= 2
    ratio = (reduced - 1) / (reduced + 1)
    lo = twos * series13(Q(1, 3)) + series13(ratio)
    hi = twos * (series13(Q(1, 3)) + remainder13(Q(1, 3))) + series13(ratio) + remainder13(ratio)
    if inverted:
        lo, hi = (-hi, -lo)
    return dict(argument=argument, inverted=inverted, twos=twos, lower=lo, upper=hi)

def log_approx(coefficients, raw_log):
    lower = min(bernstein(coefficients))
    assert lower > 0
    point = anchor(value(coefficients, Q(1, 2)))
    center = floor_at((point['lower'] + point['upper']) / 2, 14)
    residual = sub(derivative(coefficients), mul(coefficients, derivative(raw_log)))
    residual_cs = to_cheby(residual)
    residual_bound = sum(map(abs, residual_cs), Q(0))
    error = ceil_at(residual_bound / (2 * lower) + point['upper'] - point['lower'] + Q(1, 10 ** 14), 13)
    centered = add(raw_log, [center - value(raw_log, Q(1, 2))])
    return dict(coefficients=coefficients, rawLogCoefficients=raw_log, anchor=point, lower=lower, center=center, error=error, residualChebyshev=residual_cs, residualBound=residual_bound, centered=centered)

def qlean(q):
    q = Q(q)
    return str(q.numerator) if q.denominator == 1 else f'({q.numerator} / {q.denominator})'

def listlean(xs):
    return '[' + ', '.join((qlean(x) for x in xs)) + ']'

def tag(name):
    row, key = name.split('.')
    return row + key[0].upper() + key[1:]

def filetag(name):
    t = tag(name)
    return t[0].upper() + t[1:]

def encode(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, dict):
        return {k: encode(v) for k, v in value.items()}
    if isinstance(value, list):
        return [encode(x) for x in value]
    return value

def log_literal(d, coefficients, raw_log, indent):
    a = d['anchor']
    return '{\n' + indent + f'coefficients := {coefficients}\n' + indent + f'rawLogCoefficients := {raw_log}\n' + indent + 'anchor := { ' + f"argument := {qlean(a['argument'])}, inverted := {str(a['inverted']).lower()}, " + f"twos := {a['twos']}, lower := {qlean(a['lower'])}, upper := {qlean(a['upper'])}" + ' }\n' + '\n'.join((indent + k + ' := ' + (listlean(d[k]) if isinstance(d[k], list) else qlean(d[k])) for k in ['lower', 'center', 'error', 'residualChebyshev', 'residualBound'])) + ' }'
