# Moving vacancies in the rectangular Rota basis problem

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc. · Private review draft

[Paper](paper/rota_rectangular.pdf) · [TeX source](paper/rota_rectangular.tex) · [Verification](VERIFICATION.md) · [Review notes](REVIEW.md)

Given $m$ rows of rank $r$, the verified construction partitions every occurrence into $m$ bases as soon as $m\ge 4r-3$. Each column may use a different matroid provided every row is a basis in every one. A shared matroid needs only $m\ge 3r-3$.

## How the construction works

In rank 100, suppose the rows share 75 elements. Contract these elements to leave rank 25. The 100 rows exceed the required $4(25)-3=97$. After the vacancy search, 75 perfect matchings fill the empty cells with the common elements.

## Related work

The earlier rectangular bound was $36r$. Moving vacancies replaces continuous selection by an exchange search. In rank 100 the verified sufficient input count drops from 3,600 to 297 for a single matroid and 397 for separate column matroids. See [Mani and Mittal, A linear bound for the rectangular Rota basis problem](https://github.com/cosecantai/rota-rectangular). [Literature notes](NOVELTY.md) record the limits of the comparison.

## Formal statement

The declaration in [RotaRectangular/Flag.lean](RotaRectangular/Flag.lean) reads

~~~lean
theorem flagBases (M : Matroid α) (B : Fin m → Finset α)
    (width : 3*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ m r → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Rainbow M π Q
~~~

The complete statement and proof live in the linked file. [Audit.lean](Audit.lean) checks the exported declarations.

## Status

Lean verifies existence at $3r-3$ for a single matroid and $4r-3$ for separate column matroids. It also verifies the common-set bound $3|K|+3\ge 2n$. The running time remains outside the formal proof. The unrestricted conjecture remains open in this work.

The manuscript has been typeset and the included checks have run. Independent review is pending. Reconstruct the rank comparison along a chain of visits in a single matroid. Check the final vacancy count for low ranks.

## Layout

The [paper directory](paper/) contains the standalone source, PDF and [ancillary guide](paper/README.txt). The [scripts directory](scripts/) contains the reproducibility tools. The [checksums](SHA256SUMS) identify the files in this review package.

## Building

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Run the finite checks with Python 3.10 or later.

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

The [Apache License 2.0](LICENSE) covers the code. The authors retain the rights to the manuscript and PDF. Redistribution of the draft awaits approval.
