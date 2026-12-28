# Streaming Space for Spanning Partitions of Reed-Muller and Grassmann Codes

**Dmitry Khanukov** · Zenodo preprint · Revision 8 · 28 December 2026

**[Preprint DOI 10.5281/zenodo.25730014](https://doi.org/10.5281/zenodo.25730014)** · [View on Zenodo](https://zenodo.org/records/25730014) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Paper, 16 pages](note/Streaming-AI-short.pdf) · [Full proofs](PROOF.md) · [Submission source](note/Streaming-AI-short-arXiv.zip) · [BibTeX](note/cite-this-work.bib) · [Verification map](VERIFICATION.md)

A stream assigns each coordinate of a known linear code to one of two receivers. Can each receiver recover every codeword? Even if one receiver gets exactly the dimension of the code in coordinates and the other is guaranteed to span, testing the first set can still require as much memory as keeping a basis of addresses.

## Citation

For the results, cite the preprint. If you use the proofs or scripts in [release v1.0.0](https://github.com/khanukov/Streaming-Space-Lower-Bounds/releases/tag/v1.0.0), cite the verification archive as well.

| Work | DOI for this version | [BibTeX key](note/cite-this-work.bib) | All versions |
| --- | --- | --- | --- |
| Preprint, revision 8 | [10.5281/zenodo.25730014](https://doi.org/10.5281/zenodo.25730014) | `khanukov2026streaming` | [Preprint versions](https://doi.org/10.5281/zenodo.25730013) |
| Verification archive, v1.0.0 | [10.5281/zenodo.25722651](https://doi.org/10.5281/zenodo.25722651) | `khanukov2026streamingArchive` | [Archive versions](https://doi.org/10.5281/zenodo.25722650) |

## Results

The algorithm can sample **any permutation independently of the labels** and repeats it for $p$ passes. Space $S$ is measured in bits and error is at most a fixed $\varepsilon<1/2$ on each promised input.

| Result | Guarantee | Proof |
| --- | --- | --- |
| Generalized Reed–Muller and Grassmann codes | For $n/d\ge16\lceil64\ln(12/\gamma)\rceil$, where $\gamma=1-2\varepsilon$, we prove $p(S+1)=\Omega(\gamma^2(n/d)D\log Q)$ for code dimension $D$ and field size $Q$. For fixed $d$ one pass takes $\Theta_{d,\varepsilon}(n^{d+1}\log Q)$ bits. | [Theorem 1](PROOF.md#theorem-1-testing-an-information-set), §§2–4 |
| Binary Reed–Muller codes, $1\le d<n/2$ | $p(S+1)=\Omega_\varepsilon((n/d)\binom{n}{d})$ with exactly $K=\sum_{j=0}^d\binom{n}{j}$ selected points. The central one-pass gap remains of order $\sqrt n$. | [Theorem 2](PROOF.md#theorem-2-all-binary-degrees-below-half), §§4–5 |
| Detecting one low-rank sum among $M$ matrix pairs | Distinguishing all ranks $R$ from one prescribed rank $m<R$ costs $\Theta_\varepsilon(M(1+m^2\log Q))$ bits for fixed positive error. Binary scalars admit a parity test. | [Theorem 3](PROOF.md#theorem-3-detecting-one-low-rank-sum), §§5.2 and 6 |

**Reading guide.** Start with [Lemma 4](PROOF.md#lemma-4-transfer-by-concentration-on-each-fiber). A matrix row determines the address that stores it. Choosing the row after seeing the order could invalidate the error guarantee. The simulation restores the reference distribution exactly on each full layer, with a possible discrepancy on just one layer. Section 3 realizes this for both codes. Section 6 proves the communication bound by charging information on full inputs alone.

The upper bound has deterministic polynomial-time updates. The paper leaves open a matching algorithm for growing $p$. The proof needs the same order on every pass. Section 7 explains what fails for changing or adaptive orders.

## Changes in revision 8

Compared with [revision 7](https://github.com/khanukov/Streaming-Space-Lower-Bounds/tree/80077e8fc71383ef6a1485c7555f01508b3a57e7), Theorem 1 makes the error dependence explicit. Lemma 6 bounds the absolute bias of the difference of the two rank laws at each nonzero frequency by $Q^{\ell-m}/(Q^\ell-1)$, for $1\le m<\ell$. The proof conditions on all but one row. This small-rank estimate complements the specialization of Sherstov and Storozhenko used for large rank.

[FieldTransfer.lean](lean/FieldTransfer.lean) proves the signed block kernel identity and the nullity calculation for one exceptional block in an upper triangular system over any field.

## Scope compared with revision 6

The two transfer proofs are now one proof over arbitrary finite fields. In the Grassmann construction, allowing changes to the right of each pivot makes the projected system block triangular. This removes the earlier condition $k\ge d$ for $k=\lfloor n/(16d)\rfloor$. One four-point construction gives the fixed-size promise throughout the binary range. The algorithm computes a single characteristic polynomial per update.

The [34-page revision 6](https://github.com/khanukov/Streaming-Space-Lower-Bounds/blob/d7a0ea0bb17606ce03707acad5f02ca49ae907f9/note/Streaming-AI-short.pdf) preserves the separate bounded-read results, larger binary defects, extremal exchanges and alternative proofs. The [revision notes](VERIFICATION.md#reading-revision-6) clarify two statements in that version. Those additional results are outside the current submission.

[Lean 4](lean/) also checks selected binary identities. The [verification map](VERIFICATION.md) separates formal results, finite tests and historical material. The streaming and communication bounds are proved in the paper.

## Build and check

Use Bash, Git, Python 3.10 or newer, elan and a TeX Live installation with pdfLaTeX, BibTeX, Latin Modern and the recommended LaTeX packages. The Lean toolchain and Mathlib revision are pinned. A fresh build needs network access for these dependencies.

~~~sh
sha256sum -c SHA256SUMS
python3 -B scripts/check_paper.py
bash scripts/build_paper.sh
~~~

The Python script checks packaging and consistency of the preprint fields, cross-references, bibliography keys and Markdown source hash. The build writes the PDF to `build/paper/main.pdf`. To regenerate the PDF, ZIP, Markdown proof and submission fields after a source edit, run `python3 -B scripts/package_note.py`. The source archive consists of `main.tex` and `references.bib`.

~~~sh
(cd lean && lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.Ring Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.Algebra.Field.ZMod Mathlib.Data.Fintype.Powerset Mathlib.Algebra.BigOperators.Ring.Finset)
bash verify.sh
~~~

The second command builds the Lean modules, audits axioms, replays the proofs and runs the Python checks. The finite suites use the Python standard library and can also be run individually.

~~~sh
python3 -B checks/families.py
python3 -B checks/suffix.py
python3 -B checks/four_points.py
python3 -B checks/pivot.py
python3 -B checks/row_bias.py
python3 -B checks/revision.py
python3 -B checks/strengthened.py
python3 -B checks/certificate.py
python3 -B checks/layers.py
python3 -B checks/transfer.py
python3 -B checks/regression.py
python3 -B checks/placement.py
python3 -B checks/averaging.py
~~~

The [MIT license](LICENSE) applies to this repository. The replay driver retains the [original notice](notices/MCSP136-MIT.txt). Prior material is preserved in [the archive](archive/). The manuscript ends with an AI Disclosure covering research, preparation and feedback on drafts.
