"""Same faithful G3 construction; source data supplied explicitly, no root/ref/apply mode."""
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace
import re, hashlib

@dataclass
class Node:
    kind: str
    raw: str
    axis: str = ''
    knot: str = ''
    left: 'Node | None' = None
    right: 'Node | None' = None

    @property
    def leaves(self):
        return 1 if self.kind != 'cut' else self.left.leaves + self.right.leaves

class Parser:

    def __init__(self, source):
        self.s, self.i = (source, 0)

    def ws(self):
        while self.i < len(self.s) and self.s[self.i].isspace():
            self.i += 1

    def balanced(self, opening, closing):
        self.ws()
        assert self.s[self.i] == opening
        start, depth = (self.i, 0)
        while self.i < len(self.s):
            ch = self.s[self.i]
            self.i += 1
            depth += (ch == opening) - (ch == closing)
            if depth == 0:
                return self.s[start:self.i]
        raise ValueError('unclosed delimiter')

    def node(self):
        self.ws()
        start = self.i
        if self.s[self.i] == '(':
            self.i += 1
            n = self.node()
            self.ws()
            assert self.s[self.i] == ')'
            self.i += 1
            n.raw = self.s[start:self.i]
            return n
        m = re.match('\\.(cut|row|cone|empty)\\b', self.s[self.i:])
        assert m, repr(self.s[self.i:self.i + 70])
        kind = m.group(1)
        self.i += len(m.group())
        if kind == 'cut':
            self.ws()
            axis = re.match('[0-3]\\b', self.s[self.i:])
            assert axis
            axis = axis.group()
            self.i += len(axis)
            knot = self.balanced('(', ')')
            assert re.fullmatch('[()\\s0-9/+-]+', knot), knot
            left, right = (self.node(), self.node())
            return Node(kind, self.s[start:self.i], axis, knot, left, right)
        if kind == 'row':
            self.balanced('⟨', '⟩')
        return Node(kind, self.s[start:self.i])

def leaf_paths(n, path=()):
    if n.kind != 'cut':
        return {path}
    return leaf_paths(n.left, path + (0,)) | leaf_paths(n.right, path + (1,))

def canonical(n):
    if n.kind != 'cut':
        return (n.kind, re.sub('\\s+', '', n.raw).strip('()'))
    return ('cut', n.axis, re.sub('\\s+', '', n.knot), canonical(n.left), canonical(n.right))

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def render_g3(src, stem):
    args = SimpleNamespace(leaves=32)
    assert stem in {'Low0H0NegPart1', 'Low0H0Pos', 'Low0H0NegPart2'}
    rel = Path('HlawkaSchatten/BelowExponent/G3PCertBands') / (stem + '.lean')
    frozen = Path('scripts/certificates/below-exponent/source-inputs/G3PCertBands') / (stem + '.lean.txt')
    ns = 'HlawkaSchatten.BelowExponent.G3P'
    marker = f'def {stem}Tree : CertTree :=\n'
    start = src.index(marker) + len(marker)
    end = src.index('\nset_option maxRecDepth 16000 in\ntheorem ' + stem + '_ok', start)
    theorem = re.search('theorem ' + stem + '_ok : ([^\\n]+) := by decide \\+kernel', src)
    assert theorem and theorem.group(1) in [f'{stem}Tree.ok {stem}Box false = true', f'{stem}Tree.ok {stem}Box true = true']
    positive = 'true' if 'Box true' in theorem.group(1) else 'false'
    parser = Parser(src[start:end])
    tree = parser.node()
    parser.ws()
    assert parser.i == len(parser.s)
    frontier = []

    def select(n, path=(), box_path=()):
        if n.leaves <= args.leaves:
            frontier.append((n, path, box_path))
        else:
            assert n.kind == 'cut'
            select(n.left, path + (0,), box_path + ((n.axis, n.knot, 'lowerChild'),))
            select(n.right, path + (1,), box_path + ((n.axis, n.knot, 'upperChild'),))
    select(tree)
    assert sum((n.leaves for n, _, _ in frontier)) == tree.leaves
    expanded = [path + suffix for n, path, _ in frontier for suffix in leaf_paths(n)]
    assert len(expanded) == len(set(expanded)) == tree.leaves
    assert set(expanded) == leaf_paths(tree)
    chunks = {id(n): i for i, (n, _, _) in enumerate(frontier)}
    module_base = 'HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.' + stem
    namespace = ns + '.MemorySplit.' + stem
    directory = Path('HlawkaSchatten/BelowExponent/G3PCertBands/MemorySplit') / stem
    license = src[:src.index('module')].rstrip() + '\n\nmodule\n\n'
    files = {frozen: src}
    data = src[:end].rstrip() + '\n\nend ' + ns + '\n'
    assert src[src.index('def ' + stem + 'Box'):end] in data
    files[directory / 'Data.lean'] = data
    records = []
    for i, (n, path, box_path) in enumerate(frontier):
        chunk = f'Chunk{i:03d}'
        box = ns + '.' + stem + 'Box'
        for axis, knot, side in box_path:
            box = f'({box}).{side} {axis} {knot}'
        text = license + 'public import ' + module_base + '.Data\n\n'
        text += '/-! One unchanged certificate subtree, checked at its exact original box. -/\n\n'
        text += '@[expose] public section\nnamespace ' + namespace + '.' + chunk + '\n\n'
        text += 'open ' + ns + '\n\ndef box : Box := ' + box + '\n\n'
        text += 'def tree : CertTree :=\n' + n.raw + '\n\n'
        text += 'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\n'
        text += f'theorem checked : tree.ok box {positive} = true := by decide +kernel\n\n'
        text += 'end ' + namespace + '.' + chunk + '\n'
        files[directory / (chunk + '.lean')] = text
        check = Parser(n.raw)
        assert canonical(check.node()) == canonical(n)
        records.append({'index': i, 'path': list(path), 'box_path': box_path, 'leaves': n.leaves, 'source': str(directory / (chunk + '.lean')), 'sha256': digest(text)})

    def skeleton(n):
        if id(n) in chunks:
            return namespace + f'.Chunk{chunks[id(n)]:03d}.tree'
        return f'(.cut {n.axis} {n.knot} {skeleton(n.left)} {skeleton(n.right)})'

    def proof(n):
        if id(n) in chunks:
            return namespace + f'.Chunk{chunks[id(n)]:03d}.checked'
        return f'(CertTree.cut_ok\n  {proof(n.left)}\n  {proof(n.right)})'
    parent = license + 'public import ' + module_base + '.Data\n'
    parent += ''.join(('public import ' + module_base + f'.Chunk{i:03d}\n' for i in range(len(frontier))))
    parent += '\n/-! Complete original certificate, assembled from all unchanged subtree checks. -/\n\n'
    parent += 'set_option autoImplicit true\nset_option relaxedAutoImplicit true\n'
    parent += 'set_option linter.mathlibStandardSet false\n\n@[expose] public section\nnamespace ' + ns + '\n\n'
    parent += f'theorem {stem}Tree_split_eq : {stem}Tree =\n  {skeleton(tree)} := by rfl\n\n'
    parent += 'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\n'
    parent += f'theorem {stem}_ok : {theorem.group(1)} := by\n'
    parent += f'  rw [{stem}Tree_split_eq]\n  exact {proof(tree)}\n\nend ' + ns + '\n'
    assert f'theorem {stem}_ok : {theorem.group(1)} :=' in parent
    assert parent.count('decide +kernel') == 0
    files[rel] = parent
    return files
