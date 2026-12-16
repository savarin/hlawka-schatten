"""Faithful memory partition of the existing exact geometry proof source."""
import hashlib
import re
from split_geometry import parse, render, split_low9_source

def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()

def split(raw, max_nodes, parse, render):
    ns = re.findall(r'^namespace (\S+)\n', raw, re.M)
    assert len(ns) == 1 and ns[0].startswith('HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.')
    ns = ns[0]
    stem = ns.rsplit('.', 1)[1]
    begin = raw.index('set_option maxHeartbeats 0 in\nprivate theorem tetra0')
    cover = raw.index('theorem coverage')
    prefix = raw[:begin]
    helpers = raw[begin:cover].removesuffix('set_option maxHeartbeats 0 in\n')
    indices = re.findall(r'^private theorem tetra([0-9]+) ', helpers, re.M)
    assert indices == list(map(str, range(len(indices)))) and indices
    head, body = raw[cover:].split(' := by\n', 1)
    end = 'end ' + ns + '\n'
    assert body.endswith(end)
    body = body.removesuffix(end)
    assert body.startswith('  simp only [vertices]\n')
    tree_text = body[len('  simp only [vertices]\n'):].removesuffix('\n')
    tree = parse(tree_text.splitlines())
    assert '\n'.join(render(tree)) == tree_text
    base_names = re.findall(r'^    \((h[0-9]+) :', head, re.M)
    assert base_names and base_names == ['h' + str(i) for i in range(len(base_names))]
    imports = 'public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.'
    common = '@[expose] public section\nnamespace ' + ns + '\n'
    data_name, helper_name = stem + 'DataMemoryV1', stem + 'HelpersMemoryV1'
    outputs = {data_name + '.lean': prefix + end,
               helper_name + '.lean': 'module\n' + imports + data_name + '\n' + common +
               helpers.replace('private theorem tetra', 'theorem tetra') + end}
    parts, audit = [], []

    def cut(node, path):
        if node['size'] <= max_nodes:
            if node['size'] == 1:
                return node
            index = len(parts)
            theorem = f'coverageMemoryPart{index:03d}'
            module = f'{stem}Part{index:03d}MemoryV1'
            signature = head.replace('theorem coverage', 'theorem ' + theorem, 1)
            left, right = signature.split('    : ∃', 1)
            signature = left + ''.join(f'    ({k} : {v})\n' for k, v in path) + '    : ∃' + right
            text = ('module\n' + imports + helper_name + '\n' + common +
                    'set_option maxHeartbeats 0 in\n' + signature +
                    ' := by\n  simp only [vertices]\n' + '\n'.join(render(node)) + '\n' + end)
            outputs[module + '.lean'] = text
            parts.append(module)
            audit.append({'module': module, 'tree_nodes': node['size'], 'path': path,
                          'verbatim_body_sha256': sha('\n'.join(render(node)))})
            arguments = ' '.join([*base_names, *(k for k, _ in path)])
            return {'size': 1, 'lines': ['exact ' + theorem + ' a b m ' + arguments], 'original': node}
        return dict(node, left=cut(node['left'], path + [(node['name'], node['prop'])]),
                    right=cut(node['right'], path + [(node['name'], '¬ (' + node['prop'] + ')')]))

    final = cut(tree, [])

    def expand(node):
        if 'original' in node:
            return node['original']
        if 'lines' in node:
            return node
        return dict(node, left=expand(node['left']), right=expand(node['right']))

    assert '\n'.join(render(expand(final))) == tree_text
    wrapper = ('module\n' + imports + helper_name + '\n' +
               ''.join(imports + module + '\n' for module in parts) + common +
               'set_option maxHeartbeats 0 in\n' + head + ' := by\n  simp only [vertices]\n' +
               '\n'.join(render(final)) + '\n' + end)
    assert wrapper.split('theorem coverage', 1)[1].split(' := by\n', 1)[0] == head.split('theorem coverage', 1)[1]
    outputs[stem + 'Final.lean'] = wrapper
    return outputs, {'namespace': ns, 'helpers': len(indices), 'original_nodes': tree['size'],
                     'parts': audit, 'expanded_tree_exact': True, 'public_statement_identical': True,
                     'vertices_prefix_identical': True, 'max_nodes': max_nodes}

def memory_geometry_outputs(raw, filename):
    outputs, _audit = split(raw,100,parse,render)
    stem = _audit['namespace'].rsplit('.',1)[1]
    if stem=='LowCell9':
        prior=split_low9_source(raw)
        assert outputs.pop('LowCell9DataMemoryV1.lean')==prior['LowCell9DataSplitV1.lean']
        helper=outputs.pop('LowCell9HelpersMemoryV1.lean').replace('LowCell9DataMemoryV1','LowCell9DataSplitV1')
        assert helper==prior['LowCell9HelpersSplitV1.lean']
        outputs={n:t.replace('LowCell9HelpersMemoryV1','LowCell9HelpersSplitV1') for n,t in outputs.items()}
        outputs['LowCell9FinalSplitV1.lean']=outputs.pop('LowCell9Final.lean')
        return {**prior,**outputs}
    outputs[filename]=outputs.pop(stem+'Final.lean')
    return outputs
