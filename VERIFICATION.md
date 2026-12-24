# Verification record

## Scope

Lean verifies the thresholds $m\ge 3r-3$ for one matroid and $m\ge 4r-3$ for separate column matroids, and the square case when $3|K|+3\ge 2n$.

| Paper | Lean declaration |
|---|---|
| Theorem 1.1 | [`RotaRectangular.flagBases`](RotaRectangular/Flag.lean) |
| Theorem 1.2 | [`RotaRectangular.separateBases`](RotaRectangular/Separate.lean) |
| Corollary 1.3 | [`RotaRectangular.flagCommonCore`](RotaRectangular/Flag.lean) |

Rows are finite sets of labels. Lean enumerates each row, partitions the indexed occurrences and checks that each column uses distinct rows and distinct labels and forms a basis. The common-set statement orders the original rows to obtain a square. No running-time guarantee is claimed.

## Reproduction

Run from the repository root with Git, elan and Python 3 installed.

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 scripts/verify.py
~~~

The Lean 4.36.0 run checked axiom reports for 195 declarations and replayed 25 modules. [The verifier](scripts/verify.py) builds the library, runs [Audit.lean](Audit.lean), checks the required declarations and invokes [kernel replay](scripts/Replay.lean) in dependency order. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Dependencies are pinned in [lake-manifest.json](lake-manifest.json).

All 3 finite-check scripts passed separately. The PDF compiled in three pdfLaTeX passes. Lean certifies the formal statements. Reviewers should compare the exposition and citations separately.
