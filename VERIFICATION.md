# Verification record

24 December 2026 · Private review copy

Lean verifies existence at $3r-3$ for a single matroid and $4r-3$ for separate column matroids. It also verifies the common-set bound $3|K|+3\ge 2n$. The running time remains outside the formal proof.

**194 axiom reports and 24 modules replayed.** The new Flag module extends the earlier vacancy proof. The full build used cached dependencies and project objects. The build, axiom allowlist and kernel replay passed using `leanprover/lean4:v4.36.0`.

## Finite checks

All 3 Python diagnostics completed. 29,540 weighted pivot comparisons and 180 instances in the proposed range, including 40 on the Vámos matroid. The checks test particular estimates or examples. They do not establish the general theorem.
The original-walk script includes examples of failed local strategies. These are expected outputs.

## Typesetting

The standalone source passed three pdfLaTeX passes. PDF metadata, text extraction and page renders were checked. The checksums apply to the supplied files. PDF timestamps can change on rebuilding.

[Reproduction instructions](README.md#building)
