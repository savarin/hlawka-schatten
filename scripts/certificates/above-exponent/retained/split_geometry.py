#!/usr/bin/env python3
"""Original Low9 splitter over freshly regenerated constructor output only."""
import hashlib,json,re

def parse(xs):
    pad=min(len(x)-len(x.lstrip()) for x in xs if x.strip());xs=[x[pad:] for x in xs]
    if not xs[0].startswith('by_cases '):return dict(size=1,lines=xs)
    cuts=[i for i,x in enumerate(xs) if x=='·'];assert cuts[0]==1 and len(cuts)==2
    left=parse(xs[2:cuts[1]]);right=parse(xs[cuts[1]+1:]);name,prop=xs[0][len('by_cases '):].split(' : ',1)
    return dict(size=1+left['size']+right['size'],head=xs[0],name=name,prop=prop,left=left,right=right)

def render(t,indent=2):
    z=' '*indent
    if 'lines' in t:return [z+x for x in t['lines']]
    return [z+t['head'],z+'·',*render(t['left'],indent+2),z+'·',*render(t['right'],indent+2)]

def split_low9_source(raw):
    outputs = {}
    ns = 'HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9'
    start = raw.index('set_option maxHeartbeats 0 in\nprivate theorem tetra0')
    cpos = raw.index('theorem coverage')
    prefix = raw[:start]
    helpers = raw[start:cpos].removesuffix('set_option maxHeartbeats 0 in\n')
    assert helpers.count('private theorem tetra') == 20
    head, body = raw[cpos:].split(' := by\n', 1)
    body = body.removesuffix('end ' + ns + '\n')
    assert body.startswith('  simp only [vertices]\n')
    treebody = body[len('  simp only [vertices]\n'):].removesuffix('\n')
    tree = parse(treebody.splitlines())
    assert '\n'.join(render(tree)) == treebody
    imports = 'public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.'
    common = '@[expose] public section\nnamespace ' + ns + '\n'
    end = 'end ' + ns + '\n'
    modules = []
    audit = []
    parts = []

    def emit(name, text, roots, kind):
        outputs[name + '.lean'] = text
        return dict(name=name)
    emit('LowCell9DataSplitV1', prefix + end, [ns + '.vertices'], 'main-geometry-definition')
    htext = 'module\n' + imports + 'LowCell9DataSplitV1\n' + common + helpers.replace('private theorem tetra', 'theorem tetra') + end
    emit('LowCell9HelpersSplitV1', htext, [ns + f'.tetra{i}' for i in range(20)], 'main-geometry-split')
    baseargs = ' '.join((f'h{i}' for i in range(13)))

    def cut(t, path):
        if t['size'] <= 200:
            if t['size'] == 1:
                return t
            index = len(parts)
            name = f'coveragePart{index:03d}'
            sig = head.replace('theorem coverage', 'theorem ' + name)
            left, right = sig.split('    : ∃', 1)
            left += ''.join((f'    ({k} : {v})\n' for k, v in path))
            sig = left + '    : ∃' + right
            text = 'module\n' + imports + 'LowCell9HelpersSplitV1\n' + common + 'set_option maxHeartbeats 0 in\n' + sig + ' := by\n  simp only [vertices]\n' + '\n'.join(render(t)) + '\n' + end
            emit(f'LowCell9Part{index:03d}SplitV1', text, [ns + '.' + name], 'main-geometry-split')
            parts.append((index, t, path))
            audit.append(dict(part=index, original_tree_nodes=t['size'], path=path, body_sha256=hashlib.sha256('\n'.join(render(t)).encode()).hexdigest()))
            return dict(size=1, lines=['exact ' + name + ' a b m ' + baseargs + (' ' + ' '.join((k for k, _ in path)) if path else '')], original=t)
        n = dict(t)
        n['left'] = cut(t['left'], path + [(t['name'], t['prop'])])
        n['right'] = cut(t['right'], path + [(t['name'], '¬ (' + t['prop'] + ')')])
        return n
    finaltree = cut(tree, [])

    def expand(t):
        if 'original' in t:
            return t['original']
        if 'lines' in t:
            return t
        return dict(t, left=expand(t['left']), right=expand(t['right']))
    assert '\n'.join(render(expand(finaltree))) == treebody
    rootimports = ''.join((imports + f'LowCell9Part{i:03d}SplitV1\n' for i, _, _ in parts))
    roottext = 'module\n' + imports + 'LowCell9HelpersSplitV1\n' + rootimports + common + 'set_option maxHeartbeats 0 in\n' + head + ' := by\n  simp only [vertices]\n' + '\n'.join(render(finaltree)) + '\n' + end
    root = emit('LowCell9FinalSplitV1', roottext, [ns + '.coverage'], 'main-geometry-split')
    assert roottext.split('theorem coverage', 1)[1].split(' := by\n', 1)[0] == head.split('theorem coverage', 1)[1]
    return outputs
