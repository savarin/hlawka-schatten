#!/usr/bin/env python3
"""Historical Low0 helper numbering follows first leaf use, not tetrahedron enumeration.
Recovered from the original producer and its independent preserved-version audit.
Only the original planes/vertices are inputs; no saved Lean text or triangulation is read.
"""
from fractions import Fraction as F
from render_geometry import (
    SharedEmitter,vertices,tetrahedra,rat,expr,condition,
)

class FirstUseEmitter(SharedEmitter):
    def __init__(self,planes,vs,ts):
        super().__init__(planes,vs,ts)
        self.used=[]
    def leaf(self,t,indent):
        self.leaves+=1
        if t not in self.used:
            self.used.append(t)
        k=self.used.index(t);z=' '*indent
        return [z+f'have hq{i} : 0 ≤ {expr(p)} := by linarith' for i,p in enumerate(t['bary'])]+[z+f'exact tetra{k} a b m hq0 hq1 hq2 hq3']
    def helpers(self,n):
        original=self.ts
        try:
            self.ts=self.used
            return super().helpers(n)
        finally:
            self.ts=original

def low0_source(g):
    assert g['family']=='low' and g['cell']==0
    planes=[(*map(F,p),F(c)) for p,c in g['planes']]
    vs=[tuple(map(F,x['point'])) for x in g['vertices']]
    assert vertices(planes)==vs
    ts=tetrahedra(planes,vs);em=FirstUseEmitter(planes,vs,ts)
    body=em.tree(planes,list(range(len(ts))),2)
    name='LowCell0'
    text=['module','public import Mathlib.Analysis.Convex.Combination',
          'public import Mathlib.Data.Real.Basic','public import Mathlib.Tactic.FinCases',
          'public import Mathlib.Tactic.Linarith','public import Mathlib.Tactic.Ring',
          'public import Mathlib.Tactic.NormNum','@[expose] public section',
          f'namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.{name}',
          f'noncomputable def vertices : Fin {len(vs)} → Fin 3 → ℝ := !['+
          ', '.join('!['+', '.join(map(rat,p))+']' for p in vs)+']']
    text+=em.helpers(len(vs))+['set_option maxHeartbeats 0 in','theorem coverage (a b m : ℝ)']
    text+=[f'    (h{i} : {condition(p)})' for i,p in enumerate(planes)]
    text+=em.statement(len(vs))+['  simp only [vertices]']+body+[f'end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.{name}']
    return '\n'.join(text)+'\n'
