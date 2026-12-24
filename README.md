# Moving vacancies in the rectangular Rota basis problem

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

**Lean verifies the thresholds $m\ge 3r-3$ for one matroid and $m\ge 4r-3$ for separate column matroids, and the square case when $3|K|+3\ge 2n$.**

[PDF](paper/rota_rectangular.pdf) · [Standalone TeX](paper/rota_rectangular.tex) · [Verification](VERIFICATION.md) · [Literature](NOVELTY.md) · [Review](REVIEW.md)

## Construction

At rank 100, 297 input bases suffice for one matroid and 397 suffice when the columns have different matroids. Every input row must be a basis in every column matroid. Each occurrence belongs to exactly one output basis and every output basis uses distinct rows.

Moving an entry into a short column opens a vacancy in its former column. Counting the rows that block these moves proves the separate-matroid bound. A common rank function gives the sharper bound by comparing chains of flats.

## Formal results

| Paper | Lean declaration |
|---|---|
| Theorem 1.1 | [`RotaRectangular.flagBases`](RotaRectangular/Flag.lean) |
| Theorem 1.2 | [`RotaRectangular.separateBases`](RotaRectangular/Separate.lean) |
| Corollary 1.3 | [`RotaRectangular.flagCommonCore`](RotaRectangular/Flag.lean) |

## Status

The manuscript, Lean proofs, axiom audit and kernel replay are complete for the statements above. Codex checked the proof exposition and references. Human review, approval and release are pending. The repository is private. The [release checklist](REVIEW.md) records the remaining decisions.

## Reproduce the checks

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The following finite experiments are optional and separate from the proof.

~~~sh
python3 -B scripts/check_original_walks.py
python3 -B scripts/check_vacancy_flag.py
python3 -B scripts/check_vacancy_tree.py
~~~

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

~~~sh
cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_rectangular.tex || exit 1
done
~~~

## License

The [Apache License 2.0](LICENSE) covers the code. Copyright, license terms and permission to redistribute the manuscript and PDF await confirmation.
