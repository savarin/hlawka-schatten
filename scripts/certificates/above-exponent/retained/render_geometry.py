#!/usr/bin/env python3
"""Original rational MAIN geometry constructor with the original shared tetrahedron proof renderer.
Only planes and vertices from structured JSON are inputs. No archived Lean proof is an input.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import cmp_to_key
Q=F
ZERO=F(0)

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def sub(a,b):return tuple(x-y for x,y in zip(a,b))

def solve(rows):
    rows=[list(x) for x in rows]
    for col in range(3):
        k=next((k for k in range(col,3) if rows[k][col]),None)
        if k is None:return None
        rows[k],rows[col]=rows[col],rows[k]
        v=rows[col][col];rows[col]=[x/v for x in rows[col]]
        for j in range(3):
            if j!=col:
                v=rows[j][col];rows[j]=[x-v*y for x,y in zip(rows[j],rows[col])]
    return tuple(row[3] for row in rows)

def vertices(planes):
    out=set()
    for ps in combinations(planes,3):
        v=solve(ps)
        if v is not None and all(dot(p[:3],v)>=p[3] for p in planes):out.add(v)
    return sorted(out)

def affine(p,x):return dot(p[:3],x)+p[3]

def tetra_coordinates(points):
    v0,*vs=points
    columns=[sub(v,v0) for v in vs]
    # A columns are vj-v0. Solve A^T * row = unit to obtain inverse rows.
    rows=[]
    for i in range(3):
        row=solve([(*v,F(j==i)) for j,v in enumerate(columns)])
        if row is None:return None
        rows.append((*row,-dot(row,v0)))
    rows.insert(0,tuple(F(i==3)-sum(row[i] for row in rows) for i in range(4)))
    assert all(all(affine(r,v)==F(i==j) for j,v in enumerate(points)) for i,r in enumerate(rows))
    return rows

def tetrahedra(planes,vs):
    centre=tuple(sum(v[i] for v in vs)/len(vs) for i in range(3))
    seen=set();out=[]
    for plane in planes:
        face=[i for i,v in enumerate(vs) if dot(plane[:3],v)==plane[3]]
        if len(face)<3 or tuple(face) in seen:continue
        seen.add(tuple(face));axis=next(i for i,c in enumerate(plane[:3]) if c)
        axes=[i for i in range(3) if i!=axis]
        fc=[sum(vs[j][i] for j in face)/len(face) for i in axes]
        def angle(i,j):
            x,y=[vs[i][k]-fc[t] for t,k in enumerate(axes)]
            u,v=[vs[j][k]-fc[t] for t,k in enumerate(axes)]
            h=lambda a,b:0 if b>0 or (b==0 and a>=0) else 1
            if h(x,y)!=h(u,v):return -1 if h(x,y)<h(u,v) else 1
            cross=x*v-y*u
            return -1 if cross>0 else (1 if cross<0 else 0)
        face=sorted(face,key=cmp_to_key(angle))
        for j in range(1,len(face)-1):
            ids=[face[0],face[j],face[j+1]]
            bary=tetra_coordinates([centre]+[vs[i] for i in ids])
            if bary is not None:out.append(dict(ids=ids,bary=bary))
    assert out,'Full-dimensional coverage not constructed; no coverage claim'
    return out

def rat(x):
    return f'({x.numerator} : ℝ)' if x.denominator==1 else f'({x.numerator} / {x.denominator} : ℝ)'

def expr(p):return ' + '.join([f'{rat(p[i])} * {x}' for i,x in enumerate(['a','b','m']) if p[i]]+[rat(p[3])])

def condition(p):return f'{rat(p[3])} ≤ '+expr((*p[:3],ZERO))

class Emitter:
    def __init__(self,planes,vs,ts):self.planes=planes;self.vs=vs;self.ts=ts;self.count=0;self.leaves=0
    def leaf(self,t,indent):
        self.leaves+=1
        n=len(self.vs);bary=t['bary'];ids=t['ids']
        weights=[tuple(x/F(n) for x in bary[0]) for _ in range(n)]
        for k,i in enumerate(ids):weights[i]=tuple(x+y for x,y in zip(weights[i],bary[k+1]))
        z=' '*indent;out=[]
        for k,p in enumerate(bary):out.append(z+f'have hq{k} : 0 ≤ {expr(p)} := by linarith')
        out.append(z+'refine ⟨!['+', '.join(expr(w) for w in weights)+'], ?_, ?_, ?_, ?_, ?_⟩')
        out.append(z+'· intro i; fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;> linarith')
        for _ in range(4):out.append(z+'· norm_num [Fin.sum_univ_succ] <;> ring')
        return out
    def tree(self,planes,candidates,indent,focus=None,depth=0):
        self.count+=1
        assert self.count<=15000 and depth<=150,'Unfinished coverage: source construction cap'
        vs=vertices(planes);z=' '*indent
        if not vs:return [z+'exfalso',z+'linarith']
        for k in candidates:
            t=self.ts[k]
            if all(all(affine(r,v)>=0 for r in t['bary']) for v in vs):return self.leaf(t,indent)
        if not candidates:return [z+'exfalso',z+'linarith']
        k=focus if focus in candidates else candidates[0];t=self.ts[k]
        for p in t['bary']:
            vals=[affine(p,v) for v in vs]
            if max(vals)<0:
                return self.tree(planes,[j for j in candidates if j!=k],indent,None,depth+1)
        p=next((p for p in t['bary'] if min(affine(p,v) for v in vs)<0),None)
        assert p is not None
        name='hs'+str(self.count)
        positive=(*p[:3],-p[3]);negative=tuple(-x for x in positive)
        out=[z+f'by_cases {name} : 0 ≤ {expr(p)}']
        out.append(z+'·')
        out+=self.tree(planes+[positive],candidates,indent+2,k,depth+1)
        out.append(z+'·')
        out+=self.tree(planes+[negative],[j for j in candidates if j!=k],indent+2,None,depth+1)
        return out

class SharedEmitter(Emitter):

    def weights(self, t):
        n = len(self.vs)
        weights = [tuple((x / Q(n) for x in t['bary'][0])) for _ in range(n)]
        for k, i in enumerate(t['ids']):
            weights[i] = tuple((x + y for x, y in zip(weights[i], t['bary'][k + 1])))
        return weights

    def leaf(self, t, indent):
        self.leaves += 1
        z = ' ' * indent
        k = self.ts.index(t)
        return [z + f'have hq{i} : 0 ≤ {expr(p)} := by linarith' for i, p in enumerate(t['bary'])] + [z + f'exact tetra{k} a b m hq0 hq1 hq2 hq3']

    def helpers(self, n):
        result = []
        for k, t in enumerate(self.ts):
            result += ['set_option maxHeartbeats 0 in', f'private theorem tetra{k} (a b m : ℝ)'] + [f'    (hq{i} : 0 ≤ {expr(p)})' for i, p in enumerate(t['bary'])]
            result += self.statement(n) + ['  simp only [vertices]', '  refine ⟨![' + ', '.join((expr(w) for w in self.weights(t))) + '], ?_, ?_, ?_, ?_, ?_⟩', "  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]"] + ['  · norm_num [Fin.sum_univ_succ] <;> ring'] * 4 + ['']
        return result

    def statement(self, n):
        return [f'    : ∃ w : Fin {n} → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧', '      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧', '      (∑ i, w i * vertices i 2) = m := by']

def geometry_source(g):
    family,cell=g['family'],g['cell']
    planes=[(*map(F,p),F(c)) for p,c in g['planes']]
    vs=[tuple(map(F,x['point'])) for x in g['vertices']]
    assert vertices(planes)==vs
    ts=tetrahedra(planes,vs);em=SharedEmitter(planes,vs,ts)
    body=em.tree(planes,list(range(len(ts))),2)
    name=family.title()+'Cell'+str(cell)
    text=['module','public import Mathlib.Analysis.Convex.Combination',
          'public import Mathlib.Data.Real.Basic','public import Mathlib.Tactic.FinCases',
          'public import Mathlib.Tactic.Linarith','public import Mathlib.Tactic.Ring',
          'public import Mathlib.Tactic.NormNum']
    if (family,cell)!=('low',0):
        text.append('/-! Exact constructive coverage of the original closed MAIN cell. -/')
    text+=['@[expose] public section',f'namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.{name}',
           f'noncomputable def vertices : Fin {len(vs)} → Fin 3 → ℝ := !['+
           ', '.join('!['+', '.join(map(rat,p))+']' for p in vs)+']']
    text+=em.helpers(len(vs))+['set_option maxHeartbeats 0 in','theorem coverage (a b m : ℝ)']
    text+=[f'    (h{i} : {condition(p)})' for i,p in enumerate(planes)]
    text+=em.statement(len(vs))+['  simp only [vertices]']+body+[f'end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.{name}']
    return '\n'.join(text)+'\n'
