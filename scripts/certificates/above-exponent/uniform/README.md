# Uniform source reproduction

Exact rational helpers and the original emission syntax trees are retained without machine or command-line plumbing.
Frozen numeric witnesses omit old timestamps, machine paths and execution records.
Data and certificate templates include the API repairs.
The five full-product proofs are never emitted; their authored replacements stay canonical.
The UpCw split is derived from freshly rendered numeric-template source, never archived Lean.
The note in `render.py` that this split is still pending predates its integration; the
`uniform:main` job reproduces all six UpCw files.
The jobs `uniform:powers`, `uniform:main` and `uniform:paired` regenerate 193 files (109 power, 67 main with the
memory split, 17 paired) and compare them byte for byte with the committed sources ([job commands](../README.md)).
Canonical authored proof helpers and wrappers are fingerprinted separately in `../source-catalog.json`.
