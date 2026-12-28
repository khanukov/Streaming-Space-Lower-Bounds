# What was checked

## Definitions

The finite ground type in the article is represented by a type of coordinates. A point is a finite subset and a polynomial is represented by its coefficient function into ZMod 2. Evaluation sums the coefficients over the powerset of a point. A bound means every coefficient of higher cardinality is zero. The Full predicate is injectivity expressed via a trivial kernel. The proofs of the selected-color kernels even allow infinite ground types when points are finite subsets.

## Map to the paper

| Statement | Evidence | Boundary |
| --- | --- | --- |
| Section 3, Lemma 2 | LocalRank.small_zero, on_layer and paired_kernel | A distinguished coordinate t plays the role of u. Coefficients of vanishing polynomials are supported precisely on allowed collision indices. This is the zero-set statement. |
| Section 4, Lemma 3 | LocalRank.Slots.residual, high_rows, slot_system, kernel and full_iff | The incidence requirements are the fields of Slots. LocalRank.concrete instantiates them by reserving three distinct coordinates. Use k = d - 1. The proof of the opposite-color nullity via self-duality is in the manuscript. |
| Sections 5–8 | Mathematical proofs in the article and finite controls in checks/placement.py | The controls check the smallest affine-frame argument, dimension ratios and chunk-size inequalities. Information, probability, randomized correctness and communication simulation are paper proofs. |
| Section 9, Proposition 7 | LocalRank.Mask.first_stop and monochromatic | Instantiate X with the restricted nonempty domain, A with the base degree class, B with the stop-mask degree class. The lemma yields a nonempty monochromatic product. Passing to degree bounds, affine maps and field coordinates is on paper. |
| Sections 10–11, Theorem 8 and examples | Mathematical proofs in the article, finite controls in checks/regression.py | The asymptotic time and space, majority gate count and binary-tape construction are on paper. There is no transition table or end-to-end formalization of Theorem 1. |

The audit is scoped to local declarations. Compilation is followed by an explicit replay from the direct imports, with a dependency check on every replayed theorem. The allowlist contains propext, Classical.choice and Quot.sound. Reference output is in [logs/lean.txt](logs/lean.txt). The declaration count includes automatically generated helpers and is not a count of independent mathematical results.

## Finite evidence

The [rank suite](checks/regression.py) builds monomial rows directly and computes both nullities without using the proof's triangular reduction. It checks the exact defect on disjoint and overlapping inputs, balance at the odd threshold, and absence of lower-degree witnesses at defect one. It exhausts six small parameter pairs. Three larger parameter pairs use a fixed pseudo-random sample. The largest exhaustive case has 1,048,576 pairs. The suite also checks affine transformations on a subset of cases, local restrictions of mask recurrences, and majority controls.

The [placement suite](checks/placement.py) checks each of 70 midpoint cuts against 1,344 affine frames at n=3. Its minimum separation probability is 1/14. It also verifies the finite algebra in the estimates for a range of n and p. Neither suite is a proof of the general result.

[Rank output](logs/regression.txt) · [Placement output](logs/placement.txt)
