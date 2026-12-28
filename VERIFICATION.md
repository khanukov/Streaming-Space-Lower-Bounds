# Verification map

The [article](note/Streaming-AI-short.pdf) gives the proofs of the streaming theorems. The [Markdown version](PROOF.md) is generated from the same source by [render_proof.py](scripts/render_proof.py). The following table distinguishes formal statements from their use in the paper.

## Lean 4

The coefficient representation in [LocalRank.lean](lean/LocalRank.lean) uses a finite subset for each point and each monomial. Evaluation adds the coefficients over all subsets of the point in the field `ZMod 2`. A degree bound requires all higher coefficients to vanish.

| Manuscript | Main declarations | Scope |
| --- | --- | --- |
| Section 4, Lemma 6 | [Transfer.lean](lean/Transfer.lean) · `anchors_iff`, `simultaneous` | The origin and the padding unit rows leave exactly the kernel equations for a matrix. An abstract family has trivial simultaneous kernel precisely when each matrix has trivial kernel. |
| Section 4, equation (10) and Lemma 7 | `Transfer.lift_kernel`, `Transfer.lift_dimension` | The block matrix with arbitrary invertible changes of basis has an explicit kernel, linearly equivalent to that of the sum. The theorem about the distribution of the resulting matrix is proved in the text. |
| Sections 4, 5 and 8 | `Transfer.owners`, `Transfer.triangular_unique`, `Transfer.two_rows` | A deterministic implication from a mixed moment inequality, uniqueness given the coordinates at zero diagonal entries, and the local equations for one private row per party. |
| Appendix A, Lemma 14 and Corollary 15 | `LocalRank.Layer.kernel`, `full_iff`, `index` in [Layer.lean](lean/Layer.lean) | For arbitrary finite index sets, both anchors, all data rows, the unaffected probes and the new parity row give the stated scalar kernel. The coordinate version is obtained by taking a unit vector for the query. |
| Section 5, Lemma 9 | `paired_kernel`, `paired_opposite_full`, `paired_dimensions`, `paired_exact` | The paired construction has nullities equal to the number of collision indices and zero. Any nonempty intersection gives immunity exactly $d$. |
| Section 5, Lemma 10 | `concrete`, `Slots.kernel`, `Slots.opposite_selected`, `concrete_opposite_kernel`, `Slots.both_full_iff` | The incidence construction and the coefficient descriptions in both colors, including the reversed incidence system obtained by flipping the cube. |
| Section 5, dimensions and balance | `Slots.dimensions`, `Slots.balanced`, `Slots.exact_immunity` in [Consequences.lean](lean/Consequences.lean) | Under the high-row sizes and $n=2d+1$, both kernel dimensions equal the cardinality of the intersection, the size of the selected set doubled is $2^n$, and immunity equals $d$ at any collision. |
| Section 5, general definitions | `space`, `nullity`, `free_dimension`, `flip_nullity`, `ai_gt` | Nullity is Mathlib's `Module.finrank` of the coefficient submodule. Linear equivalences transfer the dimensions. Immunity is the least degree with a witness on either color. Both kernels are trivial exactly when immunity exceeds the cutoff. |
| Section 7, averaging | `Coloring.coverage`, `Coloring.weighted_bound` | Given compatible prescriptions and a per-coloring budget, the sum of retained weights controls the total weight, without independence across indices. |

The active-layer assembly in Lemmas 6 and 14, all probability estimates in Lemmas 7, 7a and 7b, the extremal set argument and construction in Theorem 11, and the algorithms are verified on paper. The rank witness, information costs, communication bounds, coloring distributions, error transfers and asymptotic estimates also remain paper proofs. In particular, the end-to-end assertions of Theorems 1, 5, 8 and 17 are outside the Lean development.

[Audit.lean](lean/Audit.lean) reports dependencies for the named results. [Replay.lean](lean/Replay.lean) imports the dependencies of each module, replays its local declarations and checks that the named targets were present. It rejects theorem dependencies outside propositional extensionality, classical choice and quotient soundness. The [log](logs/lean.txt) includes generated helper declarations. The historical development is independent of this audit.

The finite-field communication result in Section 3 is proved on paper. The algebra captured in Lean is binary, as are all of the streaming constructions. The two transfer lemmas 7a and 7b are statements about couplings, distinct from the verified linear kernel map.

## Finite checks

- [Finite-field and weighted-pair tests](checks/revision.py) use the prime fields of orders 2, 3 and 5 and the quadratic extension of order 4. They check order-two rank orbits, additive characters by exact counts, zero versus nonzero scalar certificates, and signed interpolation for 72 parameter triples. Further checks cover uniform choice among eligible pairs and the weighted second moment, the joint distribution of the chosen pair and every padding string in four small examples, the trial budget for a list of sums, the three-intersection example in Section 5 and the constants in Appendix A. [Output](logs/revision.txt)

- [Strengthened bounds](checks/strengthened.py) compares determinant recurrences with binary elimination on all 66,066 square matrices of orders one through four. It also checks 23,400 incremental basis updates and 3,840 comparisons for compressed bases. For the rank witness it computes all low-order Fourier coefficients, checks 70,510 coefficients for rectangular full-row-rank laws, and tests exact interpolation moments for every supported smaller rank in six matrix orders. The test of clipping uses toy private-coin protocols. [Output](logs/strengthened.txt)
- The same script enumerates left kernels and their multiplicities in four sizes of the block lift, tests full right-action orbits up to order three, and checks the two-color rank and degree promises for 308 padded systems, including coincident addresses. It tests residual padding laws, independent half flags with empty fibers, the earlier thinning rule, and small-rank bit encodings. These tests cover local identities and inequalities. They do not simulate all possible streaming algorithms.
- For Theorem 11, the script constructs triangular chains through $n=15$, tests all promised pairs through $n=7$, and samples promised pairs at $n=9,11$. It checks the exchange rule on 1,118,480 low–high pairs. [certificate.py](checks/certificate.py) independently verifies the [126 groups at $n=11$](checks/central-11.csv), with each set encoded as the sum of the powers of two for its zero-based elements. The certificate verifies attainment. The optimality proof uses exterior algebra. [Output](logs/certificate.txt)

- [Layers](checks/layers.py) checks both matrix ranks and the degree promise on 13,868 queries, including the zero parity vector. Small systems are exhaustive, with seeded samples at larger sizes. A separate six-cut example enumerates 7,800 posterior column distributions under data-dependent locations. It checks the character identity with rational arithmetic and entropy estimates with floating-point tolerance. [Output](logs/layers.txt)
- [Earlier transfer](checks/transfer.py) retains regression tests for the paired embedding of revision 3. It enumerates 60,504 low-dimensional matrix lifts, checks their exact conditional law, and checks 772 padded systems. It also tests ownership and the variation estimate on all 6,561 maps from eight points to three classes. [Output](logs/transfer.txt)
- [Rank regressions](checks/regression.py) compute both evaluation ranks by binary elimination on 1,053,312 pairs and include historical regression cases. Six small sizes are exhaustive. [Output](logs/regression.txt)
- [Placement](checks/placement.py) checks every midpoint cut of the three-dimensional cube against 1,344 affine frames. [Output](logs/placement.txt)
- [Averaging](checks/averaging.py) covers seven base words and 65,536 assignments of two groups to four chunks. For each distinct compatible prescription it tests all 16 colorings. [Output](logs/averaging.txt)

These tests can expose finite counterexamples. They cannot prove the asymptotic bounds.

## Source and build checks

[check_paper.py](scripts/check_paper.py) checks the source ZIP, PDF markers, bibliography keys, cross-reference labels, submission fields, version consistency and the TeX hash recorded in the Markdown mirror. [build_paper.sh](scripts/build_paper.sh) runs pdfLaTeX and BibTeX and checks the final log. Neither script checks the mathematics. The CI workflow also validates SHA-256 checksums and compares the finite test outputs with their recorded logs.
