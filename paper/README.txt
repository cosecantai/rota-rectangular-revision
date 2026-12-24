Ancillary files for the paper

    Moving vacancies in the rectangular Rota basis problem
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

Lean checks the $4r-3$ threshold, the version with separate matroids and the common-set consequence. The stronger $3r-3$ argument for a common matroid remains informal.

FILES

    rota_rectangular.tex and rota_rectangular.pdf
        Standalone manuscript source and rendered paper.
    ../README.md and ../VERIFICATION.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.
    ../RotaRectangular/VacancyTheorem.lean
        vacancyBases and its supporting development.
    ../Audit.lean, ../lean-toolchain, ../lakefile.toml and ../lake-manifest.json
        Public declarations checked, Lean version and dependency pins.

HOW TO REPRODUCE

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

lake exe cache get
python3 scripts/verify.py

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are propext, Classical.choice and Quot.sound.

Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_original_walks.py
python3 -B scripts/check_vacancy_flag.py
python3 -B scripts/check_vacancy_tree.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_rectangular.tex || exit 1
done
