Ancillary files for the paper

    "Moving vacancies in the rectangular Rota basis problem"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The repository contains the paper, formal proofs in Lean 4 with Mathlib
and finite checks.

FILES

  README.md
      The main statements, their Lean declarations and a guide to the proofs.
  RotaRectangular.lean and RotaRectangular/
      The library entry point and the proof modules.
  lean-toolchain, lakefile.toml and lake-manifest.json
      The Lean version, Lake configuration and pinned dependencies.
  Audit.lean
      Statement checks and axiom reports.
  scripts/verify.py and scripts/Replay.lean
      Build, axiom checks and kernel replay.
  scripts/check_*.py
      Supplementary finite experiments.
  paper/rota_rectangular.tex and paper/rota_rectangular.pdf
      Standalone source with bibliography and the typeset paper.

VERIFICATION

  Install Git and elan. From the repository root, run

  lake exe cache get && python3 scripts/verify.py

  The audit allows only propext, Classical.choice and Quot.sound.
  The declarations corresponding to the paper are

      RotaRectangular.flagBases
      RotaRectangular.separateBases
      RotaRectangular.flagCommonCore

  To run the optional finite checks, use the following commands.

  python3 -B scripts/check_original_walks.py
  python3 -B scripts/check_vacancy_flag.py
  python3 -B scripts/check_vacancy_tree.py

  To typeset the paper, run pdflatex rota_rectangular.tex in paper/ three times.

LICENSE

  The paper (rota_rectangular.tex and rota_rectangular.pdf) is licensed under the
  Creative Commons Attribution 4.0 International License. See paper/LICENSE.
  The Lean development and the Python scripts are licensed under the Apache
  License 2.0. See LICENSE in the top directory.
