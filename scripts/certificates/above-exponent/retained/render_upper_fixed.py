#!/usr/bin/env python3
"""Original fixed-fact exact arithmetic and renderer; native guards/I/O removed.
No Lean is invoked. All original numerical assertions remain; the caller owns timeout.
"""
from fractions import Fraction as F

DEN = 10 ** 12

TABLE = [('1', F(57, 100), F(318, 1000), F(766, 1000), F(1, 2)), ('2', F(74, 100), F(463, 1000), F(749, 1000), F(3, 5)), ('3', F(74, 100), F(517, 1000), F(735, 1000), F(604, 1000)), ('4', F(84, 100), F(554, 1000), F(721, 1000), F(644, 1000)), ('5', F(91, 100), F(591, 1000), F(703, 1000), F(667, 1000)), ('6', F(98, 100), F(638, 1000), F(670, 1000), F(693, 1000))]

def rat(x):
    return f'({x.numerator} / {x.denominator} : ℝ)'

def enc(x):
    return [x.numerator, x.denominator]

def _pair_fixed_source_original():
    facts = []
    records = []
    roots = []
    lean = []

    def check():
        pass

    def bounds(base, m, n):
        check()
        assert 0 <= base <= 1 and m > 0 and (n > 0)
        target = base.numerator ** m * DEN ** n
        scale = base.denominator ** m
        lo = 0
        hi = DEN + 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** n * scale <= target:
                lo = mid
            else:
                hi = mid
        upper = lo if lo ** n * scale == target else hi
        L, U = (F(lo, DEN), F(upper, DEN))
        assert L.numerator ** n * base.denominator ** m <= base.numerator ** m * L.denominator ** n
        assert base.numerator ** m * U.denominator ** n <= U.numerator ** n * base.denominator ** m
        return (L, U)

    def fact(base, m, n, direction):
        L, U = bounds(base, m, n)
        v = L if direction == 'lower' else U
        name = f'fixed_power_{len(facts):03}'
        row = {'name': name, 'base': enc(base), 'm': m, 'n': n, 'direction': direction, 'L': enc(L), 'U': enc(U)}
        facts.append(row)
        lemma = 'le_natRat_rpow_iff' if direction == 'lower' else 'natRat_rpow_le_iff'
        claim = f'{rat(v)} ≤ {rat(base)} ^ ({m} / {n} : ℝ)' if direction == 'lower' else f'{rat(base)} ^ ({m} / {n} : ℝ) ≤ {rat(v)}'
        lean.extend([f'private theorem {name} : {claim} := by', f'  have h := (Checks.RationalPower.{lemma}', f'    (a := {base.numerator}) (b := {base.denominator}) (c := {v.numerator}) (d := {v.denominator})', f'    (m := {m}) (n := {n}) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)', '  norm_num at h', '  exact h', ''])
        return (name, v)

    def component(R, b):
        rname, RU = fact(R, 9, 4, 'upper')
        bname, BL = fact(b, 13, 8, 'lower')
        gname, GU = fact(F(3, 20) * R / b, 13, 4, 'upper')
        assert BL > 0
        Fu = RU / (F(17, 4) * (1 - F(3, 20) / R) ** 2 * BL)
        Su = F(13, 4) * GU
        call = f'pair_base_component_fences (R := {rat(R)}) (b := {rat(b)}) (RU := {rat(RU)}) (BL := {rat(BL)}) (GU := {rat(GU)}) (by norm_num) (by norm_num) {rname} (by norm_num) {bname} {gname}'
        return (call, Fu, Su)
    lean.extend(['module', '', 'public import HlawkaSchatten.AboveExponent.UpperRay.PairFixedBudgetRules', '', '/-! Original Q7 authored global and six short-pair fixed comparisons, own exact fences. -/', '@[expose] public section', 'namespace HlawkaSchatten.AboveExponent.UpperRay', ''])
    call, Fu, Su = component(F(69, 100), F(116, 125))
    assert Fu + Su < F(196, 1000) * F(98, 100)
    assert F(116, 125) * Fu + Su < F(625, 1000) * F(286, 1000)
    lean.extend(['theorem original_global_pair_budgets :', '    pairFirstBase (69 / 100 : ℝ) (116 / 125 : ℝ) + pairSecondBase (69 / 100 : ℝ) (116 / 125 : ℝ) < (196 / 1000 : ℝ) * (98 / 100 : ℝ) ∧', '    (116 / 125 : ℝ) * pairFirstBase (69 / 100 : ℝ) (116 / 125 : ℝ) + pairSecondBase (69 / 100 : ℝ) (116 / 125 : ℝ) < (625 / 1000 : ℝ) * (286 / 1000 : ℝ) := by', f'  have h := {call}', '  norm_num at h', '  constructor', '  · nlinarith only [h.1, h.2]', '  · have hw := mul_le_mul_of_nonneg_left h.1 (by norm_num : (0 : ℝ) ≤ 116 / 125)', '    nlinarith only [hw, h.2]', ''])
    records.append({'kind': 'global', 'first_upper': enc(Fu), 'second_upper': enc(Su)})
    gpowname, Gup = fact(F(11, 25), 17, 4, 'upper')
    gsname, GsUp = fact(F(11, 25), 13, 4, 'upper')
    for num, P, D, U, R in TABLE:
        check()
        rpowname, Rup = fact(R, 17, 4, 'upper')
        base = 1 - Rup - Gup
        assert base > 0
        rootname, bLo = fact(base, 4, 17, 'lower')
        assert bLo > F(116, 125)
        call, Fu, Su = component(R, bLo)
        assert Fu + Su < F(196, 1000) * P
        floorclaim = f'{rat(bLo)} ≤ shortPairHeadFloor {rat(R)}'
        lean.extend([f'private theorem short_head_lower_{num} : {floorclaim} := by', f'  have hroot : {rat(bLo)} ≤ (1 - {rat(Rup)} - {rat(Gup)}) ^ (4 / 17 : ℝ) := by', f'    convert! {rootname} using 1 <;> norm_num', f'  exact short_pair_head_floor_lower {rpowname} {gpowname} (by norm_num) hroot', '', f'theorem original_short_pair_endpoint_{num} :', f'    (116 / 125 : ℝ) < shortPairHeadFloor {rat(R)} ∧', f'      pairFirstBase {rat(R)} (shortPairHeadFloor {rat(R)}) + pairSecondBase {rat(R)} (shortPairHeadFloor {rat(R)}) < (196 / 1000 : ℝ) * {rat(P)} := by', f'  have h := {call}', '  norm_num at h', f'  have ha := pair_base_antitone (R := {rat(R)}) (b0 := {rat(bLo)}) (by norm_num) (by norm_num) short_head_lower_{num}', f'  have hk : pairFirstBase {rat(R)} {rat(bLo)} + pairSecondBase {rat(R)} {rat(bLo)} < (196 / 1000 : ℝ) * {rat(P)} := by nlinarith only [h.1, h.2]', '  constructor', f'  · have hl := short_head_lower_{num}', f'    have hn : (116 / 125 : ℝ) < {rat(bLo)} := by norm_num', '    linarith only [hl, hn]', '  · nlinarith only [hk, ha.1, ha.2]', ''])
        uname, Uup = fact(U, 17, 4, 'upper')
        dname, Dup = fact(D, 17, 4, 'upper')
        assert Uup + Dup < F(331, 1000)
        n = (F(7, 5) - P) / F(87, 100)
        assert R * P + n * U - 1 > 0
        lean.extend([f'theorem original_short_unit_reserve_{num} : {rat(U)} ^ (17 / 4 : ℝ) + {rat(D)} ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by', f'  nlinarith only [{uname}, {dname}]', '', f'theorem original_short_secant_{num} : 0 < {rat(R)} * {rat(P)} + ((7 / 5 : ℝ) - {rat(P)}) / (87 / 100 : ℝ) * {rat(U)} - 1 := by norm_num', ''])
        if int(num) <= 2:
            assert P / (n + F(100, 119)) <= D
            lean.extend([f'theorem original_short_first_diagonal_{num} : {rat(P)} / (((7 / 5 : ℝ) - {rat(P)}) / (87 / 100 : ℝ) + 100 / 119) ≤ {rat(D)} := by norm_num', ''])
        else:
            w = max(F(0), P - n * D)
            wname, Wup = fact(w, 13, 4, 'upper')
            dlname, Dlow = fact(D, 13, 4, 'lower')
            assert F(639, 1000) * Wup + 2 * GsUp < F(1361, 1000) * Dlow
            lean.extend([f'theorem original_short_second_diagonal_{num} :', f'    (639 / 1000 : ℝ) * (max 0 ({rat(P)} - (((7 / 5 : ℝ) - {rat(P)}) / (87 / 100 : ℝ)) * {rat(D)})) ^ (13 / 4 : ℝ) +', f'      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * {rat(D)} ^ (13 / 4 : ℝ) := by', '  norm_num', f'  nlinarith only [{wname}, {gsname}, {dlname}]', ''])
        records.append({'kind': 'short', 'num': num, 'P': enc(P), 'D': enc(D), 'U': enc(U), 'R': enc(R), 'bLo': enc(bLo), 'first_upper': enc(Fu), 'second_upper': enc(Su)})
    lean.extend(['theorem original_short_transport_anchors : (4 / 5 : ℝ) ^ (4 : ℕ) < (517 / 1000 : ℝ) ∧', '    (98 / 100 : ℝ) - ((42 / 100 : ℝ) / (87 / 100 : ℝ)) * (517 / 1000 : ℝ) < (4 / 5 : ℝ) := by norm_num', '', 'end HlawkaSchatten.AboveExponent.UpperRay', ''])
    return ('\n'.join(lean), dict(facts=facts, records=records, roots=roots))

def _theta_fixed_source_original():
    facts = []
    records = []
    roots = []
    lean = []

    def check():
        pass

    def fact(base, direction):
        check()
        assert base >= 0
        target = base.numerator ** 13 * DEN ** 4
        scale = base.denominator ** 13
        lo = 0
        hi = DEN
        while hi ** 4 * scale < target:
            hi *= 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** 4 * scale <= target:
                lo = mid
            else:
                hi = mid
        upper = lo if lo ** 4 * scale == target else hi
        L, U = (F(lo, DEN), F(upper, DEN))
        v = L if direction == 'lower' else U
        assert L.numerator ** 4 * base.denominator ** 13 <= base.numerator ** 13 * L.denominator ** 4
        assert base.numerator ** 13 * U.denominator ** 4 <= U.numerator ** 4 * base.denominator ** 13
        name = f'entry_theta_power_{len(facts):03}'
        facts.append({'name': name, 'base': enc(base), 'L': enc(L), 'U': enc(U), 'direction': direction})
        lemma = 'le_natRat_rpow_iff' if direction == 'lower' else 'natRat_rpow_le_iff'
        claim = f'{rat(v)} ≤ {rat(base)} ^ (13 / 4 : ℝ)' if direction == 'lower' else f'{rat(base)} ^ (13 / 4 : ℝ) ≤ {rat(v)}'
        lean.extend([f'private theorem {name} : {claim} := by', f'  have h := (Checks.RationalPower.{lemma}', f'    (a := {base.numerator}) (b := {base.denominator}) (c := {v.numerator}) (d := {v.denominator})', '    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)', '  norm_num at h', '  exact h', ''])
        return (name, v)
    lean.extend(['module', '', 'public import HlawkaSchatten.AboveExponent.Checks.Powers', 'public import Mathlib.Tactic.Linarith', '', '/-! Original Q5 theta fixed comparisons; every rational power decided by the Lean kernel. -/', '@[expose] public section', 'namespace HlawkaSchatten.AboveExponent.UpperRay', ''])
    a, al = fact(F(31, 25), 'lower')
    b, bu = fact(F(124, 119), 'upper')
    assert F(1361, 1000) * al - F(639, 1000) * bu > 2
    lean.extend(['theorem original_entry_theta_ratio_fixed :', '    2 < (1361 / 1000 : ℝ) * (31 / 25 : ℝ) ^ (13 / 4 : ℝ) -', '      (639 / 1000 : ℝ) * (124 / 119 : ℝ) ^ (13 / 4 : ℝ) := by', f'  nlinarith only [{a}, {b}]', ''])
    c, cu = fact(F(29, 50), 'upper')
    for li, lam in enumerate([F(0), F(639, 1000)]):
        for zi, z in enumerate([F(0), F(50, 81), F(69, 100)]):
            w = min(F(21, 20) * z, 1 - F(57, 100) * z)
            a, wu = fact(w, 'upper')
            b, zu = fact(z, 'upper')
            assert lam * wu + zu + (2 - lam) * cu < F(133, 200)
            name = f'original_entry_theta_other_input_{li}_{zi}'
            lean.extend([f'theorem {name} :', f'    {rat(lam)} * {rat(w)} ^ (13 / 4 : ℝ) + {rat(z)} ^ (13 / 4 : ℝ) +', f'      (2 - {rat(lam)}) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by', f'  nlinarith only [{a}, {b}, {c}]', ''])
            records.append({'kind': 'other-input', 'lambda': enc(lam), 'z': enc(z), 'w': enc(w), 'upper': enc(lam * wu + zu + (2 - lam) * cu), 'lemma': name})
    for zi, z in enumerate([F(57, 100), F(69, 100)]):
        w = 1 - F(18, 25) * z
        a, wu = fact(w, 'upper')
        b, zu = fact(z, 'upper')
        for di, D in enumerate([F(257, 250) * z + F(609, 5000), F(24, 25) * z + F(4031, 25000)]):
            c, dl = fact(D, 'lower')
            assert F(639, 1000) * wu + 2 * zu < F(1361, 1000) * dl
            name = f'original_entry_theta_terminal_{di}_{zi}'
            lean.extend([f'theorem {name} :', f'    (639 / 1000 : ℝ) * {rat(w)} ^ (13 / 4 : ℝ) + 2 * {rat(z)} ^ (13 / 4 : ℝ) <', f'      (1361 / 1000 : ℝ) * {rat(D)} ^ (13 / 4 : ℝ) := by', f'  nlinarith only [{a}, {b}, {c}]', ''])
            records.append({'kind': 'terminal', 'z': enc(z), 'w': enc(w), 'D': enc(D), 'lemma': name})
    lean.extend(['end HlawkaSchatten.AboveExponent.UpperRay', ''])
    return ('\n'.join(lean), dict(facts=facts, records=records, roots=roots))

def column_fixed_source():
    facts = []
    records = []
    roots = []
    lean = []

    def check():
        pass

    def fact(base, m, n, direction):
        check()
        assert base >= 0 and m > 0 and (n > 0)
        target = base.numerator ** m * DEN ** n
        scale = base.denominator ** m
        lo = 0
        hi = DEN
        while hi ** n * scale < target:
            hi *= 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** n * scale <= target:
                lo = mid
            else:
                hi = mid
        upper = lo if lo ** n * scale == target else hi
        L, U = (F(lo, DEN), F(upper, DEN))
        v = L if direction == 'lower' else U
        assert L.numerator ** n * base.denominator ** m <= base.numerator ** m * L.denominator ** n
        assert base.numerator ** m * U.denominator ** n <= U.numerator ** n * base.denominator ** m
        name = f'column_power_{len(facts):03}'
        facts.append({'name': name, 'base': enc(base), 'm': m, 'n': n, 'direction': direction, 'L': enc(L), 'U': enc(U)})
        lemma = 'le_natRat_rpow_iff' if direction == 'lower' else 'natRat_rpow_le_iff'
        claim = f'{rat(v)} ≤ {rat(base)} ^ ({m} / {n} : ℝ)' if direction == 'lower' else f'{rat(base)} ^ ({m} / {n} : ℝ) ≤ {rat(v)}'
        lean.extend([f'private theorem {name} : {claim} := by', f'  have h := (Checks.RationalPower.{lemma}', f'    (a := {base.numerator}) (b := {base.denominator}) (c := {v.numerator}) (d := {v.denominator})', f'    (m := {m}) (n := {n}) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)', '  norm_num at h ⊢ <;> exact h', ''])
        return (name, v)

    def theorem(name, body):
        roots.append(name)
        lean.extend([f'theorem {name} ' + body, ''])
    lean.extend(['module', '', 'public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixedRules', 'public import HlawkaSchatten.AboveExponent.Checks.Powers', '', '/-! Original Q5 column and later negative-entry fixed comparisons, own exact integer fences. -/', '@[expose] public section', 'namespace HlawkaSchatten.AboveExponent.UpperRay', ''])
    rootname, L = fact(F(1, 2), 4, 17, 'lower')
    capname, cap = fact(F(1, 2), 13, 17, 'upper')
    zU = (1 - L) / F(57, 100)
    zname, zpow = fact(zU, 13, 4, 'upper')
    theorem('original_column_half_break_power', f': entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) ≤ {rat(zpow)} := by\n  exact entry_column_break_power_upper (by norm_num) {rootname} (by norm_num) {zname}')
    cname, cu = fact(F(113, 200), 13, 4, 'upper')
    z54name, z54 = fact(F(27, 50), 13, 4, 'upper')
    w54 = 1 - F(57, 100) * F(27, 50)
    w54name, w54pow = fact(w54, 13, 4, 'upper')
    for li, lam in enumerate([F(0), F(639, 1000)]):
        for zi, (wterm, zterm, wp, zp, fnames) in enumerate([('(1 / 2 : ℝ) ^ (13 / 17 : ℝ)', '(0 : ℝ)', cap, F(0), [capname, cname]), ('(1 / 2 : ℝ) ^ (13 / 17 : ℝ)', 'entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ)', cap, zpow, [capname, 'original_column_half_break_power', cname]), (f'{rat(w54)} ^ (13 / 4 : ℝ)', '(27 / 50 : ℝ) ^ (13 / 4 : ℝ)', w54pow, z54, [w54name, z54name, cname])]):
            assert lam * wp + zp + (2 - lam) * cu < F(133, 200)
            theorem(f'original_column_565_endpoint_{li}_{zi}', f":\n    {rat(lam)} * {wterm} + {zterm} + (2 - {rat(lam)}) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by\n  nlinarith only [{', '.join(fnames)}]")
            records.append({'kind': '565', 'lambda': enc(lam), 'endpoint': zi, 'upper': enc(lam * wp + zp + (2 - lam) * cu)})
    for tag, n in [('061', F(61, 100)), ('100', F(1))]:
        Y = F(83, 50) - n
        Z = 1 + n
        T = (1 - F(113, 200) * n) / F(153, 200)
        yn, YL = fact(Y, 13, 4, 'lower')
        zn, ZL = fact(Z, 13, 4, 'lower')
        tn, TU = fact(T, 13, 4, 'upper')
        assert F(39, 25) * TU / YL + TU / ZL < 1
        theorem('original_column_rho765_M0_' + tag, f':\n    {rat(T)} ≤ ((39 / 25 : ℝ) / {rat(Y)} ^ (13 / 4 : ℝ) + 1 / {rat(Z)} ^ (13 / 4 : ℝ)) ^ (-(4 / 13 : ℝ)) := by\n  exact entry_M0_lower_of_fences (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {yn} {zn} {tn} (by norm_num)')
        records.append({'kind': 'M0', 'n': enc(n), 'T': enc(T), 'Y': enc(Y), 'Z': enc(Z)})
    rn, RU = fact(F(153, 200), 17, 4, 'upper')
    gn, GU = fact(F(27, 50), 17, 4, 'upper')
    assert RU + GU < F(2, 5) and 2 * GU < F(2, 5)
    theorem('original_column_loss_mass_cap', f':\n    (153 / 200 : ℝ) ^ (17 / 4 : ℝ) + (27 / 50 : ℝ) ^ (17 / 4 : ℝ) < (2 / 5 : ℝ) ∧\n      2 * (27 / 50 : ℝ) ^ (17 / 4 : ℝ) < (2 / 5 : ℝ) := by\n  constructor <;> nlinarith only [{rn}, {gn}]')
    lr, LL = fact(F(3, 5), 4, 17, 'lower')
    assert LL > F(17, 20)
    theorem('original_column_loss_root_lower', f': (17 / 20 : ℝ) ≤ (3 / 5 : ℝ) ^ (4 / 17 : ℝ) := by\n  linarith only [{lr}]')
    for tag, g, u in [('448', F(56, 125), F(113, 200)), ('440', F(11, 25), F(5, 8))]:
        theta = F(119, 100)
        N = F(21, 100)
        C = F(1043, 1000)
        aa = g * theta
        bb = g * (1 + theta * N) - C * theta
        cc = g * N + C * u * N
        assert 4 * aa * cc - bb * bb > 0
        theorem('original_negative_' + tag + '_quadratic', f'(x : ℝ) :\n    (1043 / 1000 : ℝ) * ((119 / 100 : ℝ) * x - {rat(u)} * (21 / 100 : ℝ)) ≤\n      {rat(g)} * ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ))) := by\n  nlinarith only [sq_nonneg ({rat(2 * aa)} * x + {rat(bb)})]')
    theorem('original_column_rho765_linear', ': {n : ℝ} → n ≤ (61 / 100 : ℝ) →\n    1 - (113 / 200 : ℝ) * n ≤ (153 / 200 : ℝ) * ((7 / 5 : ℝ) - (87 / 100 : ℝ) * n) := by\n  intro n hn\n  linarith only [hn]')
    theorem('original_column_rho714_linear', ': {n : ℝ} → (21 / 100 : ℝ) ≤ n →\n    1 - (5 / 8 : ℝ) * n ≤ (357 / 500 : ℝ) * ((7 / 5 : ℝ) - (87 / 100 : ℝ) * n) := by\n  intro n hn\n  linarith only [hn]')
    lean.extend(['end HlawkaSchatten.AboveExponent.UpperRay', ''])
    return ('\n'.join(lean), dict(facts=facts, records=records, roots=roots))

def column_budget_source(prior_data):
    facts = []
    records = []
    roots = []
    lean = []

    def check():
        pass

    def fact(base, m, n, direction):
        check()
        assert base >= 0 and m > 0 and (n > 0)
        target = base.numerator ** m * DEN ** n
        scale = base.denominator ** m
        lo = 0
        hi = DEN
        while hi ** n * scale < target:
            hi *= 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** n * scale <= target:
                lo = mid
            else:
                hi = mid
        upper = lo if lo ** n * scale == target else hi
        L, U = (F(lo, DEN), F(upper, DEN))
        v = L if direction == 'lower' else U
        assert L.numerator ** n * base.denominator ** m <= base.numerator ** m * L.denominator ** n
        assert base.numerator ** m * U.denominator ** n <= U.numerator ** n * base.denominator ** m
        name = f'column_power_{len(facts):03}'
        facts.append({'name': name, 'base': enc(base), 'm': m, 'n': n, 'direction': direction, 'L': enc(L), 'U': enc(U)})
        lemma = 'le_natRat_rpow_iff' if direction == 'lower' else 'natRat_rpow_le_iff'
        claim = f'{rat(v)} ≤ {rat(base)} ^ ({m} / {n} : ℝ)' if direction == 'lower' else f'{rat(base)} ^ ({m} / {n} : ℝ) ≤ {rat(v)}'
        lean.extend([f'private theorem {name} : {claim} := by', f'  have h := (Checks.RationalPower.{lemma}', f'    (a := {base.numerator}) (b := {base.denominator}) (c := {v.numerator}) (d := {v.denominator})', f'    (m := {m}) (n := {n}) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)', '  norm_num at h ⊢ <;> exact h', ''])
        return (name, v)

    def theorem(name, body):
        roots.append(name)
        lean.extend([f'theorem {name} ' + body, ''])
    lean.extend(['module', '', 'public import HlawkaSchatten.AboveExponent.UpperRay.ColumnBudgetFixedRules', 'public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed', 'public import HlawkaSchatten.AboveExponent.Checks.Powers', '', '/-! Original Q5 column and later negative-entry fixed comparisons, own exact integer fences. -/', '@[expose] public section', 'namespace HlawkaSchatten.AboveExponent.UpperRay', ''])
    assert prior_data['facts'][0]['base'] == [1, 2] and prior_data['facts'][0]['m'] == 4 and (prior_data['facts'][0]['n'] == 17)
    halfL = F(*prior_data['facts'][0]['L'])
    halfZU = (1 - halfL) / F(57, 100)
    assert F(*prior_data['facts'][2]['base']) == halfZU and prior_data['facts'][2]['m'] == 13 and (prior_data['facts'][2]['n'] == 4)
    halfPU = F(*prior_data['facts'][2]['U'])
    rho = F(153, 200)
    rname, RU = fact(rho, 17, 4, 'upper')
    g54 = F(27, 50)
    g448 = F(56, 125)
    g54n, G54 = fact(g54, 17, 4, 'upper')
    g448n, G448 = fact(g448, 17, 4, 'upper')
    c565 = F(113, 200)
    c625 = F(5, 8)
    c565n, C565 = fact(c565, 13, 4, 'upper')
    c625n, C625 = fact(c625, 13, 4, 'upper')
    l448n, L448 = fact(g448, 13, 4, 'upper')
    root7n, L7 = fact(F(7, 10), 4, 17, 'lower')
    zU7 = (1 - L7) / F(57, 100)
    z7n, Z7 = fact(zU7, 13, 4, 'upper')
    theorem('original_column_seven_break_power', f': entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ) ≤ {rat(Z7)} := by\n  exact entry_column_break_power_upper (by norm_num) {root7n} (by norm_num) {z7n}')
    cases = [('565_high_left', g54, g54n, G54, F(1, 2), F(0), c565, c565n, C565, 'entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ)', 'original_column_half_break_power', halfPU), ('565_high_right', g54, g54n, G54, F(1), F(639, 1000), c565, c565n, C565, 'entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ)', 'original_column_half_break_power', halfPU), ('625_low_left', g448, g448n, G448, F(0), F(0), c625, c625n, C625, f'{rat(g448)} ^ (13 / 4 : ℝ)', l448n, L448), ('625_low_right', g448, g448n, G448, F(7, 10), F(639, 1000), c625, c625n, C625, f'{rat(g448)} ^ (13 / 4 : ℝ)', l448n, L448), ('625_high_left', g448, g448n, G448, F(7, 10), F(0), c625, c625n, C625, 'entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ)', 'original_column_seven_break_power', Z7), ('625_high_right', g448, g448n, G448, F(1), F(639, 1000), c625, c625n, C625, 'entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ)', 'original_column_seven_break_power', Z7)]
    for tag, g, gn, GU, X, ell, c, cn, CU, loss_expr, loss_name, LU in cases:
        xn, XU = fact(X, 13, 17, 'upper')
        YU = max(RU * (1 - X) + GU, 2 * GU)
        left = ell * XU + (2 - ell) * CU + LU + F(91, 100) * YU
        assert left < 1
        name = 'original_column_budget_' + tag
        theorem(name, f':\n    {rat(ell)} * {rat(X)} ^ (13 / 17 : ℝ) + (2 - {rat(ell)}) * {rat(c)} ^ (13 / 4 : ℝ) +\n      {loss_expr} < 1 - (91 / 100 : ℝ) * oldColumnMass {rat(rho)} {rat(g)} {rat(X)} := by\n  exact column_budget_payment_of_fences (rho := {rat(rho)}) (g := {rat(g)}) (X := {rat(X)})\n    (ell := {rat(ell)}) (c := {rat(c)}) (loss := {loss_expr})\n    (RU := {rat(RU)}) (GU := {rat(GU)}) (XU := {rat(XU)}) (CU := {rat(CU)}) (LU := {rat(LU)})\n    (by norm_num) (by norm_num) (by norm_num) {rname} {gn} {xn} {cn} {loss_name} (by norm_num)')
        records.append({'kind': tag, 'rho': enc(rho), 'g': enc(g), 'X': enc(X), 'ell': enc(ell), 'c': enc(c), 'loss_upper': enc(LU), 'strict_gap_lower': enc(1 - left), 'lemma': name})
    lean.extend(['end HlawkaSchatten.AboveExponent.UpperRay', ''])
    return ('\n'.join(lean), dict(facts=facts, records=records, roots=roots))


def pair_fixed_source():
    import re
    text,data=_pair_fixed_source_original()
    text,count=re.subn(r'(?m)(^  have h := pair_base_component_fences[^\n]* )(fixed_power_[0-9]+)$',
                      lambda m:m[1]+'(by convert! '+m[2]+' using 1 <;> norm_num)',text)
    assert count==7
    return text,data

def theta_fixed_source():
    text,data=_theta_fixed_source_original()
    before='  norm_num at h\n  exact h\n'
    assert text.count(before)==23
    return text.replace(before,'  norm_num at h ⊢ <;> exact h\n'),data
