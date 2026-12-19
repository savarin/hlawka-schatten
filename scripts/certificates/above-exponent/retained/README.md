# Retained source reproduction

The 38 jobs render main data, mixed sources, local semantics and 35 integer-corner hull wrappers.
The wrappers use the exact rational planes and ordered points in `inputs/*-geometry.json`.
They reproduce the public hull interfaces and integer payloads without old geometry proofs or Git history.
`CornerHull/IntegerCheck.lean` and `CornerHull/Geometry.lean` are canonical authored sources.
No retired coverage module, archived Lean output or corner-predicate evaluation is an input to rendering.
The retained semantic constructor uses one original data record, not retired Lean output.
The catalog has 155 generated files; all 38 jobs must match every output byte before reproduction passes.
The `original_catalog_sha256` and `initial_byte_evidence` fields identify earlier records outside this package.
Reproduction uses the bundled inputs, constructors and source hashes.
Uniform and below-exponent reproduction remain separate jobs under the complete source driver.
This is a source check only. Lean and independent proof replay establish the mathematical claims.
