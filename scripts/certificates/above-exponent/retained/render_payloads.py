#!/usr/bin/env python3
"""Recovered MAIN typed payload constructors from original record/cell/vertex/knot metadata."""
from fractions import Fraction
from render_hulls import COPYRIGHT

def cells(rows,kind):
    selected=[r for r in rows if r['kind']==kind]
    count={'low':21,'floor':8,'peaks':6}[kind];knots=2 if kind=='low' else 5
    assert len(selected)=={'low':360,'floor':315,'peaks':200}[kind]
    result=[]
    for cell in range(count):
        group=[r for r in selected if r['meta']['cell']==cell]
        vertices=sorted({r['meta']['vertex'] for r in group});assert vertices==list(range(len(vertices)))
        ordered=[]
        for vertex in vertices:
            items=sorted([r for r in group if r['meta']['vertex']==vertex],key=lambda r:r['meta']['knot'])
            assert [r['meta']['knot'] for r in items]==list(range(knots))
            ordered.append(items)
        if kind=='low':
            projection=tuple(map(Fraction,group[0]['meta']['projection']))
            name={(Fraction(0),Fraction(1,9)):'low',(Fraction(1,9),Fraction(1)):'high',(Fraction(0),Fraction(1)):'whole'}[projection]
            assert all(tuple(map(Fraction,r['meta']['projection']))==projection for r in group)
        else:name=None
        result.append(dict(cell=cell,vertices=len(vertices),rows=ordered,kind=name))
    return result

def payload_source(rows,kind):
    data=cells(rows,kind);low=kind=='low';title={'low':'Low','floor':'Floor','peaks':'Peak'}[kind];short=title.lower();count=len(data)
    if low:
        text=COPYRIGHT+'\nmodule\n\npublic import Mathlib.Tactic.FinCases\n\n'
    else:text=COPYRIGHT+'module\n'
    text+=''.join(f'public import HlawkaSchatten.AboveExponent.Checks.Main{title}Final.Cell{i:03d}\n' for i in range(count))
    if low:
        text+='''
/-!
# Exact original LOW payloads

Every original vertex and both closed knots select their already checked
literal rows. Only existing proof terms are reused, not numerical tests.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support

/-- Complete typed original cell payload, with no missing vertex, knot or default row. -/
structure LowCellPayload where
  vertexCount : ℕ
  parameters : Fin vertexCount → LowParameters
  rows : Fin vertexCount → Fin 2 → Row
  theta : Fin 3 → ℚ
  kind : ProjectionKind
  bindings : ∀ v k, (parameters v).check k.val (rows v k) = true
  rowChecks : ∀ v k, (rows v k).check = true
  sameTheta : ∀ v, (parameters v).theta = theta
  sameKind : ∀ v, (parameters v).kind = kind

'''
    else:
        doc=('Original complete8floor payloads, with every315paid correspondence and scalar check.' if kind=='floor' else 'Complete original6peak cells with every200paid signature and scalar proof.')
        text+=f'/-! {doc} -/\n@[expose] public section\nnamespace HlawkaSchatten.AboveExponent.Checks.Main{title}\nopen HlawkaSchatten.AboveExponent.Checks.Support\n'
        if kind=='peaks':text+='\n'
        text+=f'''structure {title}CellPayload where
  vertexCount : ℕ
  parameters : Fin vertexCount → {title}Parameters
  rows : Fin vertexCount → Fin 5 → Row
  xyz : Fin 3 → ℚ
  bindings : ∀ v k,(parameters v).check k (rows v k)=true
  rowChecks : ∀ v k,(rows v k).check=true
  sameXYZ : ∀ v,(parameters v).xyz=xyz
'''
        if kind=='peaks':text+='\n'
    for cell in data:
        c=cell['cell'];n=cell['vertices'];prefix=f'HlawkaSchatten.AboveExponent.Checks.Main{title}Final.Cell{c:03d}'
        if low:text+=f'/-- Original cell {c}: every one of its {n} vertices and both literal knots. -/\n'
        text+=f'def {short}CellPayload{c:03d} : {title}CellPayload where\n  vertexCount := {n}\n'
        text+='  parameters := !['+', '.join(prefix+'.params'+str(i) for i in range(n))+']\n'
        text+='  rows := !['+', '.join('!['+', '.join('HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow'+str(r['serial'])+'.row' for r in group)+']' for group in cell['rows'])+']\n'
        text+=('  theta := '+prefix+'.theta\n  kind := .'+cell['kind']+'\n') if low else '  xyz := '+prefix+'.xyz\n'
        for field in ['bindings','rowChecks']:
            text+=f'  {field} := by\n    intro v k\n    fin_cases v <;> fin_cases k\n'
            for group in cell['rows']:
                for row in group:
                    text+='    · exact '+(prefix+'.checked'+str(row['serial']) if field=='bindings' else 'HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow'+str(row['serial'])+'.checked')+'\n'
        text+=('  sameTheta := by\n    intro v\n    fin_cases v <;> rfl\n  sameKind := by\n    intro v\n    fin_cases v <;> rfl\n\n' if low else '  sameXYZ := by\n    intro v\n    fin_cases v <;> rfl\n')
    if low:text+='/-- All original21 cells have a finite index; no default cell or dropped boundary. -/\n'
    text+=f'def {short}CellPayloads : Fin {count} → {title}CellPayload :=\n  !['+', '.join(f'{short}CellPayload{c:03d}' for c in range(count))+']\n'
    if low:text+='\n'
    return text+f'end HlawkaSchatten.AboveExponent.Checks.Main{title}\n'
