# Reproducing the generated proof sources

The three subdirectories contain the constructors and exact inputs for the generated sources:
`uniform`, `retained` and `below-split`. They render source text; they do not invoke Lean.
Lean and the independent proof replays establish the mathematical claims.

`source-catalog.json` identifies the covered files, their contents and the producer of each generated file.
It covers every Lean file under `HlawkaSchatten/AboveExponent/`, the fourth Challenge and Solution, and 157 split
below-exponent files. The wrapper `HlawkaSchatten/AboveExponent.lean` and all four modules under
`HlawkaSchatten/AllExponents/` (`FromCritical`, `ConstantOne`, `BestConstant` and `ComplexDiagonal`) are outside the
catalog. See the [below-exponent guide](../README.md) for the other certificate families.
The field `authored` means canonical source not emitted by these commands; it does not mean human authorship.

From the repository root, list the available jobs:

```sh
python3 scripts/certificates/above-exponent/reproduce.py --list
```

Check the full catalog without running a constructor:

```sh
python3 scripts/certificates/above-exponent/reproduce.py \
  --source-root . --catalog-only --report /tmp/above-catalog-new.json
```

Run a job from the list, using a new report path for each run:

```sh
python3 scripts/certificates/above-exponent/reproduce.py \
  --source-root . --job below-split:all157 --report /tmp/above-split-new.json
```

Reports must be outside both the source tree and this tool directory. Existing reports are never overwritten.
`--list` lists jobs. `--catalog-only` checks the catalog without running a constructor. A job verifies the catalog
before and after running its constructor, checks the exact output set and compares the emitted bytes with the
supplied source tree. Run on a clean checkout to compare with a commit. The constructor has at most 540 seconds
within a 590-second limit for verification and reproduction. Argument processing and final report writing are
outside that limit. Run all 42 jobs sequentially to reproduce all 505 generated files in this catalog. This checks
source reproducibility only.

After a reviewed change, update any affected package manifests and integrity hashes first. `refresh_catalog.py`
refreshes the retained inventory and top-level catalog. It checks the uniform and split source hashes against their
existing manifests. Validate the catalog and run the reproduction jobs separately.
