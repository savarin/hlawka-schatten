#!/usr/bin/env python3
"""Original sixteen-row structured curve table and its uniform kernel-check modules."""
from fractions import Fraction as F
from render_hulls import COPYRIGHT

FIELDS = ("zPowLeft", "xLeft", "root3Left", "zPowRight", "xRight", "root3Right", "innerLower", "zLower")

def lean_table(rows):
    out = ["module", "", "public import HlawkaSchatten.AboveExponent.Checks.CurveTrial", "",
           "/-! Proposed exact bounds only; every finite check remains a Lean kernel obligation. -/", "",
           "@[expose] public section", "", "namespace HlawkaSchatten.AboveExponent", "",
           "def curveTrialTable : Fin 4 → Fin 4 → CurveTrialFences :=", "  !["]
    for j in range(4):
        out.append("    ![")
        for r in range(4):
            item = rows[4*j+r]
            assert (item["j"], item["r"]) == (j, r)
            out.append("      {")
            for name in FIELDS:
                q = F(item["fields"][name])
                out.append(f"        {name} := ({q.numerator} / {q.denominator} : ℚ)")
            out.append("      }" + ("," if r < 3 else ""))
        out.append("    ]" + ("," if j < 3 else ""))
    out += ["  ]", "", "end HlawkaSchatten.AboveExponent", ""]
    return "\n".join(out)

def curve_data_source(rows):
    assert len(rows)==16
    return COPYRIGHT+'\n'+lean_table(rows)

def _curve_row_source_common(j,r):
    assert 0<=j<4 and 0<=r<4
    return COPYRIGHT+f"\nmodule\n\npublic import HlawkaSchatten.AboveExponent.Reduction.TrialCurveData\n\n/-! # The original curve trial at knot part ({j}, {r}) -/\n\n@[expose] public section\n\nnamespace HlawkaSchatten.AboveExponent\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n-- Exact integer power comparisons use the bounded driver's wall-clock limit.\n/-- Only this original row's eight root fences and three coefficient signs. -/\ntheorem curveTrialTable_row{j}{r} :\n    curveRowCheck {j} {r} (curveTrialTable {j} {r}) = true := by\n  decide +kernel\n\nend HlawkaSchatten.AboveExponent\n"

def curve_all_source():
    pairs=[(j,r) for j in range(4) for r in range(4)]
    text=COPYRIGHT+'\nmodule\n\n'
    text+=''.join(f'public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow{j}{r}\n' for j,r in pairs)
    text+='public import Mathlib.Tactic.FinCases\n\n/-! # Exact aggregation of all sixteen original curve rows -/\n\n'
    text+='@[expose] public section\n\nnamespace HlawkaSchatten.AboveExponent\n\n'
    text+='/-- Every typed original row is checked, with no finite premise or omitted index. -/\n'
    text+='theorem curveTrialTable_checks : ∀ j r, curveRowCheck j r (curveTrialTable j r) = true := by\n'
    text+='  intro j r\n  fin_cases j <;> fin_cases r\n'
    text+=''.join(f'  · exact curveTrialTable_row{j}{r}\n' for j,r in pairs)
    return text+'\nend HlawkaSchatten.AboveExponent\n'


def curve_row_source(j,r):
    text=_curve_row_source_common(j,r)
    if (j,r)==(0,2):
        text=text.replace("-- Exact integer power comparisons use the bounded driver's wall-clock limit.\n", '')
    return text
