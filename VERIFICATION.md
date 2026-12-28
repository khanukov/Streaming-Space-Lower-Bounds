# What was checked

## Definitions

The finite ground type in the article is represented by a type of coordinates. A point is a finite subset and a polynomial is represented by its coefficient function into ZMod 2. Evaluation sums the coefficients over the powerset of a point. A bound means every coefficient of higher cardinality is zero. The Full predicate is injectivity expressed via a trivial kernel. The proofs of the selected-color kernels even allow infinite ground types when points are finite subsets.

## Revised manuscript

The [10-page note](note/Streaming-AI-short.pdf) contains the full mathematical proof. The [Lean file](lean/LocalRank.lean) uses the namespace `LocalRank`. It proves the following components.

| Statement | Main declarations | What is checked |
| --- | --- | --- |
| Section 3, Lemma 2 | `small_zero`, `on_layer`, `paired_kernel`, `paired_opposite_full` | The selected-color coefficients are supported on collision indices. The opposite color has trivial kernel by the complemented ball when $n\ge2d+2$. |
| Section 4, Lemma 3 | `concrete`, `Slots.kernel`, `Slots.full_iff` | The four points for each index satisfy the incidence conditions of `Slots`. The residual coefficients of the first color are exactly those permitted by the intersection. Use $k=d-1$. |
| Section 4, change of basis | `eval_flip`, `flip_bound`, `flip_involutive`, `flip_add` | Flipping every bit acts by an additive involution on coefficients, respects evaluation and preserves the degree bound. |
| Section 4, other color | `Slots.opposite_selected`, `concrete_opposite_kernel`, `Slots.both_full_iff` | The unselected color in flipped coordinates has the same incidences with the players exchanged. This gives the opposite coefficient description and a criterion for both colors to have trivial kernel. |
| Section 7, equation (4) | `Coloring.coverage`, `Coloring.weighted_bound` | If each index specifies at most $k$ compatible owners, at least a $2^{-k}$ fraction of colorings respect that index. A per-coloring bound on the sum of retained nonnegative weights gives a bound on the full sum with factor $2^k$. Take $k=2tq$ and the squared acceptance gaps as weights. |

**Scope.** The Lean statements describe coefficients. The dimension and index counts and the exact-immunity promise are derived in the paper. No Lean declaration proves the information bound, the affine placement probabilities, the streaming simulation, its per-coloring budget or the combination of scales. Theorem 1 and the fixed-order indexing argument are not formalized end to end.

## Earlier manuscript

The [14-page version](paper/Streaming-AI.pdf) gives a different proof of the opposite nullity by self-duality. That argument and its original schedule bounds are on paper. For its Section 9, `Mask.first_stop` and `Mask.monochromatic` prove the first-stop identity and a nonempty monochromatic product under the closure hypotheses in the source. The degree, time, tape and circuit analyses in Sections 9–11 are paper proofs.

## Replay

The audit is scoped to local declarations. Compilation is followed by an explicit replay from the direct imports, with a dependency check on every replayed theorem. The allowlist contains propext, Classical.choice and Quot.sound. Reference output is in [logs/lean.txt](logs/lean.txt). The declaration count includes automatically generated helpers and is not a count of independent mathematical results.

## Finite evidence

The [rank suite](checks/regression.py) builds monomial rows directly and computes both nullities without using the proof's triangular reduction. It checks the exact defect on disjoint and overlapping inputs, balance at the odd threshold, and absence of lower-degree witnesses at defect one. It exhausts six small parameter pairs. Three larger parameter pairs use a fixed pseudo-random sample. The largest exhaustive case has 1,048,576 pairs. The suite also checks affine transformations on a subset of cases, local restrictions of mask recurrences, and majority controls.

The [placement suite](checks/placement.py) checks each of 70 midpoint cuts against 1,344 affine frames at n=3. Its minimum separation probability is 1/14. It also verifies the finite algebra in the estimates for a range of n and p. The [averaging suite](checks/averaging.py) checks conflicts and first successful scales on seven address words, including omitted and repeated addresses. It exhausts the 65,536 assignments of two four-address groups to four chunks, merging assignments with identical compatible prescriptions. For each resulting prescription it enumerates all 16 colorings with exact rational weights. These experiments are finite checks.

[Rank output](logs/regression.txt) · [Placement output](logs/placement.txt) · [Averaging output](logs/averaging.txt)
