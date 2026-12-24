# Moving vacancies in the rectangular Rota basis problem

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

**Lean verifies the thresholds $m\ge 3r-3$ for one matroid and $m\ge 4r-3$ for separate column matroids, and the square case when $3|K|+3\ge 2n$.**

[PDF](paper/rota_rectangular.pdf) · [Standalone TeX](paper/rota_rectangular.tex)

## Construction

At rank 100, 297 input bases suffice for one matroid and 397 suffice when the columns have different matroids. Every input row must be a basis in every column matroid. Each occurrence belongs to exactly one output basis and every output basis uses distinct rows.

Moving an entry into a short column opens a vacancy in its former column. Counting the rows that block these moves proves the separate-matroid bound. A common rank function gives the sharper bound by comparing chains of flats.

## Formal results

| Paper | Lean declaration |
|---|---|
| Theorem 1.1 | [`RotaRectangular.flagBases`](RotaRectangular/Flag.lean) |
| Theorem 1.2 | [`RotaRectangular.separateBases`](RotaRectangular/Separate.lean) |
| Corollary 1.3 | [`RotaRectangular.flagCommonCore`](RotaRectangular/Flag.lean) |

The type `Occ m r` indexes entries by row and position. `Rainbow` partitions these entries into bases with distinct rows in each column. `Grid` gives a square arrangement in which every column is a basis.

### Theorem 1.1 ([RotaRectangular.flagBases](RotaRectangular/Flag.lean))

```lean
theorem flagBases (M : Matroid α) (B : Fin m → Finset α)
    (width : 3*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ m r → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Rainbow M π Q
```

### Theorem 1.2 ([RotaRectangular.separateBases](RotaRectangular/Separate.lean))

```lean
theorem separateBases {α : Type*} {m r : ℕ}
    (M : Fin m → Matroid α) (B : Fin m → Finset α)
    (width : 4*r ≤ m + 3) (rank : ∀ j, (M j).eRank = r)
    (rows : ∀ j i, (M j).IsBase (B i : Set α)) :
    ∃ π : Fin m × Fin r → α,
      (∀ i, Function.Injective (fun k => π (i,k)) ∧
        Set.range (fun k => π (i,k)) = (B i : Set α)) ∧
      ∃ Q : Fin m → Finset (Fin m × Fin r),
        (∀ e : Fin m × Fin r, ∃! j, e ∈ Q j) ∧
        ∀ j, (Q j).card = r ∧
          Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧
          Set.InjOn π ↑(Q j) ∧ (M j).IsBase (π '' (Q j : Set (Fin m × Fin r)))
```

### Corollary 1.3 ([RotaRectangular.flagCommonCore](RotaRectangular/Flag.lean))

```lean
theorem flagCommonCore (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 2*n ≤ 3*K.card + 3) : Grid M B
```

## Status

Lean verifies the results listed above. The axiom audit covers 195 declarations and the kernel replay covers 25 project modules. The finite checks are supplementary.

## Layout

- [paper/](paper/) contains the manuscript, PDF and instructions for rebuilding the paper.
- [RotaRectangular.lean](RotaRectangular.lean) imports the development.
- [Flag.lean](RotaRectangular/Flag.lean) proves the single-matroid threshold and the common-set corollary.
- [Separate.lean](RotaRectangular/Separate.lean) handles a different matroid in each column.
- [Audit.lean](Audit.lean) checks the declarations and reports their axioms.
- [scripts/verify.py](scripts/verify.py) runs the build, audit and [kernel replay](scripts/Replay.lean).

## Building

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

The Lean code and Python checks are licensed under the Apache License 2.0.
See [`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The paper (the `.tex` and `.pdf` files in `paper/`) is licensed under the
[Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/).
See [`paper/LICENSE`](paper/LICENSE). Copyright 2026 Coresource AI, Inc.
