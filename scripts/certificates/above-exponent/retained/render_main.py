#!/usr/bin/env python3
"""Original MAIN row constructor; batches compose fresh row bodies in original serial order."""
from fractions import Fraction as F

def q(q):
    q=F(q)
    return '('+str(q.numerator)+' / '+str(q.denominator)+')'

def main_row_source(row):
    name='MainRow'+str(row['serial'])
    lines=['module','public import HlawkaSchatten.AboveExponent.Checks.Support','/-! A final original-weight MAIN support row. -/',
        '@[expose] public section','namespace HlawkaSchatten.AboveExponent.Checks.MainFinal.'+name,
        'open HlawkaSchatten.AboveExponent.Checks.Support','def row : Row :=',
        '  ⟨'+q(row['fee'])+', '+q(row['target'])+', [']
    cols=[]
    for col in row['columns']:
        bs=[]
        for b in col:
            rr=[]
            for v in b['requests']:
                rr.append('⟨'+str(v['k'])+', '+str(v['r'])+', '+', '.join(q(v[x]) for x in ['c','d','e','lo','hi','bound'])+', .'+v['mode']+'⟩')
            bs.append('⟨'+q(b['offset'])+', ['+',\n'.join(rr)+']⟩')
        cols.append('    ⟨['+',\n'.join(bs)+']⟩')
    lines += [',\n'.join(cols)+']⟩','-- Finite arithmetic is paid by Lean, not an assumed checker result.',
        'set_option maxRecDepth 32768 in','set_option maxHeartbeats 0 in',
        'theorem checked : row.check = true := by','  decide +kernel',
        'end HlawkaSchatten.AboveExponent.Checks.MainFinal.'+name]
    text='\n'.join(lines)+'\n'
    return text


def main_batch_source(rows):
    assert rows and [r['serial'] for r in rows] == list(range(rows[0]['serial'],rows[-1]['serial']+1))
    header = ('module\npublic import HlawkaSchatten.AboveExponent.Checks.Support\n'
              '/-! Final MAIN rows; original payload and theorem bodies, one compilation unit. -/\n'
              '@[expose] public section\n')
    pieces=[]
    for row in rows:
        lines=main_row_source(row).splitlines()
        assert lines[0]=='module' and lines[1]=='public import HlawkaSchatten.AboveExponent.Checks.Support'
        assert lines[3]=='@[expose] public section'
        pieces.append('\n'.join([lines[2],*lines[4:]]))
    return header+'\n'.join(pieces)+'\n'
