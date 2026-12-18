# Reproducing the generated proof sources

The three subdirectories contain the constructors and exact inputs for the generated sources:
`uniform`, `retained` and `below-split`. They render source text; they do not invoke Lean.
Lean and the independent proof replays establish the mathematical claims.

`source-catalog.json` identifies the covered files, their contents and the producer of each generated file.
It covers every Lean file under `HlawkaSchatten/AboveExponent/`, the fourth Challenge and Solution, and the 157 split
below-exponent sources. The three `HlawkaSchatten/AllExponents/` modules are outside its scope.
The rest of the inherited library has its own source and reproduction instructions.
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
Each invocation verifies the catalog before and after the selected constructor, including its exact output set.
It compares every emitted file byte for byte with the corresponding committed source.
The constructor limit is 540 seconds; the entire invocation is bounded by 590 seconds.
Run all listed jobs sequentially for complete source reproduction. The corner layout has 42 jobs and 505 outputs.
This checks reproducibility, not proof validity, kernel runtime or memory use.

After an authorized source change, `refresh_catalog.py` refreshes inventory and hashes only.
It does not prove source reproduction or mathematics; run the catalog and reproduction checks separately.
