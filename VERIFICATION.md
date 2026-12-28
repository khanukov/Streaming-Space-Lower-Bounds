# Verification map

The [paper](note/Streaming-AI-short.pdf) contains the proofs of Theorems 1–3. The [Markdown version](PROOF.md) is generated from the same TeX file. The Lean development checks selected binary statements and two linear-algebra arguments over arbitrary fields. All three main theorems require arguments outside Lean.

## Lean 4

| Part of revision 8 | Formal statement | Scope |
| --- | --- | --- |
| §1, binary interpretation | [Consequences.lean](lean/Consequences.lean) · `space`, `nullity`, `free_dimension`, `flip_nullity`, `ai_gt` | The immunity threshold is equivalent to two trivial binary kernels. Nullity is the dimension of a coefficient submodule. |
| §2, equation (3) | [FieldTransfer.lean](lean/FieldTransfer.lean) · `signed_kernel`, `signed_dimension` | Over any field the signed block lift, including its invertible change of variables, has a kernel linearly equivalent to that of the sum. The law of that kernel is a paper proof. [Transfer.lean](lean/Transfer.lean) retains the earlier binary calculation. |
| §3.1, local equations | [Transfer.lean](lean/Transfer.lean) · `anchors_iff`, `simultaneous` | Local binary conditions on affine coefficients and simultaneous triviality of kernels. The Newton interpolation proof and layer count are on paper. |
| §3.2, triangularity | [FieldTransfer.lean](lean/FieldTransfer.lean) · `triangular_kernel`, `triangular_dimension` | Given invertible aggregate diagonal blocks for the earlier and later layers, the whole system has the nullity of the middle block. The wedge expansion, pivot sets, suffix count and invertibility of those aggregate blocks are proved in the paper. |
| §5.1, four-point table | [LocalRank.lean](lean/LocalRank.lean) · `Slots.kernel`, `Slots.opposite_selected`, `Slots.opposite_kernel`, `Slots.both_full_iff` | The abstract incidence conditions imply the coefficient descriptions, including the reversed system at the central degree. The first occupied pair construction introduced in revision 7 and the count of its groups are proved on paper. |
| §5.1, central degree | [Consequences.lean](lean/Consequences.lean) · `Slots.dimensions`, `Slots.balanced`, `Slots.exact_immunity` | Under the size and incidence hypotheses at $n=2d+1$, both nullities equal the collision count, the selected set has size $2^{n-1}$ and a collision gives immunity $d$. |
| §5.3, compatible assignments | [LocalRank.lean](lean/LocalRank.lean) · `Coloring.coverage`, `Coloring.weighted_bound` | A finite averaging inequality conditional on compatible prescriptions and a budget. The protocol, affine placement and probability estimates are paper arguments. |

The law comparison in Lemma 4, the Grassmann construction and concentration proof, the algorithm, the off-center size and rank argument, the disjointness and rank information inequalities in Lemmas 5–7 and the complexity bounds are proved in the paper.

[Audit.lean](lean/Audit.lean) reports dependencies. [Replay.lean](lean/Replay.lean) checks local declarations against the kernel and rejects theorem dependencies beyond propositional extensionality, classical choice and quotient soundness. The [recorded log](logs/lean.txt) contains the version, local builds, printed axiom dependencies and replay results from the [field extension run](https://github.com/khanukov/Streaming-Space-Lower-Bounds/actions/runs/52318817021). Totals include helper declarations. CI rebuilds the pinned Lean project and runs the audit and replay.

## Finite checks

The tests use exhaustive enumeration where stated and seeded examples elsewhere. They can detect counterexamples to local claims. They do not establish the asymptotic bounds.

| Check | What it compares | Recorded output |
| --- | --- | --- |
| [General fields](checks/families.py) | Direct ranks of 32 affine and 32 Grassmann examples, the signed lift over fields of orders 2, 3, 4, 5 and a second-moment test over 20,160 basis changes. | [Log](logs/families.txt) |
| [Grassmann layers](checks/suffix.py) | Pivot recovery and projected rank in 200 instances including $d>k$. Exact suffix and graph-intersection counts include all 65,536 pairs in one binary example. | [Log](logs/suffix.txt) |
| [Basis updates](checks/pivot.py) | 1,218 full coefficient comparisons and 12,636 prefix ranks with independent elimination over three fields. | [Log](logs/pivot.txt) |
| [Four points](checks/four_points.py) | All 20 admissible parameter pairs for $3\le n\le10$, with 5,816 inputs. Both colors at degrees $d$ and $d-1$, selection size and cross-group incidences. Exhaustive for at most six groups, sampled for larger systems with every intersection size represented. | [Log](logs/four_points.txt) |
| [Row conditioning in Lemma 6](checks/row_bias.py) | Exhaustive histograms for 1,485 nonzero frequencies and 1,996 signed comparisons over fields of orders 2, 3, 4 and 5. At $Q=2,\ell=2,m=1$ the bound $2/3$ is attained. | [Log](logs/row_bias.txt) |
| [Signed estimates and kernels](checks/strengthened.py) | Low-order Fourier coefficients, interpolation, toy clipping examples, binary lifts, conditional laws and residual padding. Also includes earlier constructions. | [Log](logs/strengthened.txt) |
| [Field checks](checks/revision.py) | Small-field character and rank identities and checks of earlier extensions. | [Log](logs/revision.txt) |
| [Placement](checks/placement.py) and [averaging](checks/averaging.py) | Small affine frames, assignment and weighting identities. | [Placement](logs/placement.txt) · [Averaging](logs/averaging.txt) |

## Reading revision 6

The [previous tree](https://github.com/khanukov/Streaming-Space-Lower-Bounds/tree/d7a0ea0bb17606ce03707acad5f02ca49ae907f9) preserves the longer version and its [original coverage map](https://github.com/khanukov/Streaming-Space-Lower-Bounds/blob/d7a0ea0bb17606ce03707acad5f02ca49ae907f9/VERIFICATION.md). Its theorem numbers differ. Two clarifications apply to the earlier text.

- Revision 6, Lemma 14. The displayed right kernel is in coordinates **before** multiplying by $G_0$. For the product, apply $G_0^{-1}$ to the columns. The left kernel and nullity estimate are unchanged.
- Revision 6, Corollary 2. The constructed negative inputs have immunity exactly $d$. The lower bound holds even with that additional promise. A larger defect alone need not force this equality. At $d=2$ and $n\ge5$ take the flat $x_1=x_2=0$ minus one point with all remaining coordinates one. The surviving points contain the radius-two ball in $n-2$ variables, so the first nullity is $2n-1$. A polynomial of degree at most two supported on that flat must be a scalar multiple of $(1+x_1)(1+x_2)$. Requiring it to vanish at the removed point forces it to be zero. Thus the opposite nullity is zero, yet $x_1$ vanishes on the selected set. Revision 7 uses the exact-degree inference only at unit defect.

The remaining suites retain regression coverage for earlier versions. [Certificate](checks/certificate.py) covers the triangular exchange example, [layers](checks/layers.py) the parity alternative, [transfer](checks/transfer.py) the earlier paired lift and [regression](checks/regression.py) earlier binary ranks. See [logs](logs/) for the outputs. [Layer.lean](lean/Layer.lean) and declarations for other previous constructions remain in the replay.

## Build checks

[check_paper.py](scripts/check_paper.py) checks packaging, author and version metadata, citations, reference labels and the source hash. [build_paper.sh](scripts/build_paper.sh) compiles the paper and checks the final log. The [workflow](.github/workflows/verify.yml) also checks the manifest, finite outputs, Lean and the generated Markdown.
