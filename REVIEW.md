# Review and release checklist

## Technical review, 24 December 2026

- [x] Compare all three numbered statements with the [formal declarations](VERIFICATION.md).
- [x] Build from fresh project objects with pinned dependencies, check 195 axiom reports and replay 25 modules. Run all three finite experiments.
- [x] Reconstruct the vacancy count, the weighted comparison and the common-set argument. Check boundary cases and the projection back to labels.
- [x] Check the references against the [preceding paper](https://hexagonmath.org/2612.06446v2) and [Arndt et al., Section 6.1](https://arxiv.org/html/2508.19473v3#S6.SS1). See [literature notes](NOVELTY.md).
- [x] Compare contributor details with the preceding upload. Rebuild and inspect all five PDF pages. Confirm that the PDF links to the exact Lean [source revision](https://github.com/cosecantai/rota-rectangular-revision/tree/62e5e3654a513afd4922d55a26c4ed2f619f79eb).

## Proof checks

**Occurrences.** An independent column has as many distinct labels as occurrences since its cardinality equals the rank of the projected labels. Disjointness concerns occurrences. A label may recur in different rows and columns.

**Counting.** Each visit after the first adds at most one previously unseen obstruction, including a first visit on another branch. For rank one, the column bound is zero and contradicts the nonempty level set immediately. At rank two the sufficient widths are three and five. With no rows or rank zero the empty assignment suffices.

**Common rank.** Each step of the chain removes one direction. If a row restores this direction, any column spanning the row restores it too. The weight can only increase because the rank above the final flat increases while the additional rank supplied by the flat decreases. The singleton case counts its home column once when its sole unreached occurrence was assigned. For rank one the required number of spanning columns is zero.

**Common set.** The residual rank after contraction is the original rank minus the common-set size. The vacant cells form a regular bipartite graph. Perfect matchings restore one copy per row and column of each common element. Zero vacancies require no matching.

## Human decisions before release

- [ ] Both contributors should review the final PDF, especially the transfer search and weighted comparison, and approve their names, order, affiliation, emails and AI disclosure.
- [ ] Choose whether to submit this distinct proof as a new paper citing the earlier one or as a revision. Confirm copyright, redistribution permission and the manuscript license.
- [ ] Complete the venue’s contributor, AI-use and human-understanding declarations for this work. The previous declarations do not transfer.
- [ ] Decide whether to seek an outside reader’s review. Codex performed the technical review above.

## Release checks

- [ ] After approval, make the linked Lean revision accessible to readers and test it while signed out. If the publication process changes the commit URL, update the source link and rebuild before submission.
- [ ] Submit the approved PDF and matching standalone TeX. After posting, record the permanent citation and release version in the README.
