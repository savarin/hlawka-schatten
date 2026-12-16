"""Retained geometry and mixed families, without retired endpoint outputs."""
import hashlib
import json
from source_io import HERE, write, new_output


def geometry_inputs():
    pins = json.loads((HERE / 'geometry-inputs.json').read_text())
    result = {}
    for pin in pins['inputs']:
        path = HERE / pin['path']
        assert hashlib.sha256(path.read_bytes()).hexdigest() == pin['sha256']
        data = json.loads(path.read_text())
        assert all(g['family'] == pin['family'] and g['cell'] == i for i, g in enumerate(data))
        result[pin['family']] = data
    assert set(result) == {'low', 'floor', 'peaks'}
    return result


def emit_geometry(output, family, cell):
    from render_geometry import geometry_source
    from render_low0 import low0_source
    from split_geometry import split_low9_source
    output = new_output(output)
    data = geometry_inputs()[family][cell]
    if (family, cell) == ('low', 0):
        outputs = {'LowCell0V4.lean': low0_source(data)}
    else:
        text = geometry_source(data)
        outputs = (split_low9_source(text) if (family, cell) == ('low', 9)
                   else {family.title() + f'Cell{cell}Final.lean': text})
    config_path=HERE/'geometry-memory.json'
    if config_path.exists():
        config=json.loads(config_path.read_text())
        assert config['format']==1 and config['max_nodes']==100
        if [family,cell] in config['cells']:
            from split_geometry_memory import memory_geometry_outputs
            raw=outputs['LowCell0V4.lean'] if (family,cell)==('low',0) else text
            filename='LowCell0V4.lean' if (family,cell)==('low',0) else family.title()+f'Cell{cell}Final.lean'
            outputs=memory_geometry_outputs(raw,filename)
    for name, text in outputs.items():
        write(output, 'MainGeometryFinal/' + name, text)


def emit_misc(output):
    from render_hulls import low_hull_source, floor_hull_source, peak_hull_source
    from render_high import higher_nodes_source
    from render_curve import curve_data_source, curve_row_source, curve_all_source
    from render_corner import corner_source
    from render_upper_fixed import pair_fixed_source, theta_fixed_source, column_fixed_source, column_budget_source
    from render_lower_fixed import lower_fixed_source
    from render_mixed import higher_charge_source, higher_side_source
    from render_payloads import payload_source, cells
    from render_dispatch import dispatch_source
    from emit_main import main_rows
    output = new_output(output)
    for family, directory, renderer in [
        ('low', 'MainLowHulls', low_hull_source),
        ('floor', 'MainFloorHulls', floor_hull_source),
        ('peaks', 'MainPeakHulls', peak_hull_source)]:
        for item in geometry_inputs()[family]:
            write(output, f'{directory}/Cell{item["cell"]:03d}.lean', renderer(item))
    pin = json.loads((HERE / 'high-inputs.json').read_text())
    path = HERE / pin['path']
    assert hashlib.sha256(path.read_bytes()).hexdigest() == pin['sha256']
    write(output, 'HighFinal/HigherNodes.lean', higher_nodes_source(json.loads(path.read_text())))
    pin = json.loads((HERE / 'curve-inputs.json').read_text())
    path = HERE / pin['path']
    assert hashlib.sha256(path.read_bytes()).hexdigest() == pin['sha256']
    target = output / 'HlawkaSchatten/AboveExponent/Reduction/TrialCurveData.lean'
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(curve_data_source(json.loads(path.read_text())))
    for j in range(4):
        for r in range(4):
            write(output, f'TrialCurveRow{j}{r}.lean', curve_row_source(j, r))
    write(output, 'TrialCurveAll.lean', curve_all_source())
    write(output, 'CornerOriginalCells.lean', corner_source())
    column = None
    for name, renderer in [
        ('PairFixedBudgetsV2.lean', pair_fixed_source),
        ('EntryThetaFixedV2.lean', theta_fixed_source), ('ColumnFixed.lean', column_fixed_source)]:
        text, data = renderer()
        if name == 'ColumnFixed.lean':
            column = data
        target = output / 'HlawkaSchatten/AboveExponent/UpperRay' / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
    for name, text in [('ColumnBudgetFixed.lean', column_budget_source(column)[0]),
                       ('LowerFixedAnchorV2.lean', lower_fixed_source()[0])]:
        (output / 'HlawkaSchatten/AboveExponent/UpperRay' / name).write_text(text)
    higher = json.loads((HERE / 'inputs/higher-mixed.json').read_text())
    write(output, 'HighFinal/HigherChargeData.lean', higher_charge_source(higher))
    write(output, 'HighFinal/HigherSideData.lean', higher_side_source(higher))
    main = main_rows()
    for kind, title in [('low', 'Low'), ('floor', 'Floor'), ('peaks', 'Peak')]:
        write(output, f'Main{title}Payloads.lean', payload_source(main, kind))
    for cell in cells(main, 'low'):
        target = output / f'HlawkaSchatten/AboveExponent/Geometry/MainLowDispatch/Cell{cell["cell"]:03d}.lean'
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(dispatch_source(cell))
