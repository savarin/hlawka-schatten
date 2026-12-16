#!/usr/bin/env python3
"""Regenerate original MAIN arithmetic rows/batches and their metadata bindings."""
import argparse,gzip,hashlib,json
from pathlib import Path
from source_io import HERE,write
from render_main import main_row_source,main_batch_source
from render_bindings import low_binding_source,floor_binding_source,peak_binding_source

def main_rows():
    pin=json.loads((HERE/'main-inputs.json').read_text());path=HERE/pin['path']
    assert path.stat().st_size==pin['bytes'] and hashlib.sha256(path.read_bytes()).hexdigest()==pin['sha256']
    rows=[]
    with gzip.open(path,'rb') as stream:
        for expected in pin['records']:
            line=stream.readline();assert len(line)==expected['bytes'] and hashlib.sha256(line).hexdigest()==expected['sha256']
            row=json.loads(line);assert row['serial']==expected['serial'] and row['kind']==expected['kind'];rows.append(row)
        assert stream.read()==b'', 'extra MAIN input'
    assert [r['serial'] for r in rows]==list(range(1,876))
    return rows

def emit(output):
    output=Path(output).resolve();assert not output.exists();output.mkdir(parents=True)
    rows=main_rows()
    write(output,'MainFinal/MainRow1.lean',main_row_source(rows[0]))
    for batch,start in enumerate(range(2,876,50),1):
        selected=[r for r in rows if start<=r['serial']<min(start+50,876)]
        write(output,f'MainFinal/MainBatch{batch:03d}.lean',main_batch_source(selected))
    for kind,count,family,render in [('low',21,'MainLowFinal',low_binding_source),('floor',8,'MainFloorFinal',floor_binding_source),('peaks',6,'MainPeakFinal',peak_binding_source)]:
        selected=[r for r in rows if r['kind']==kind]
        for cell in range(count):
            write(output,f'{family}/Cell{cell:03d}.lean',render(selected,cell))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',type=Path,required=True)
    emit(parser.parse_args().output)
