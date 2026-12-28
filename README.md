# Streaming Space Lower Bounds for Algebraic Immunity

**Dmitry Khanukov** · Research preprint · 27 December 2026

[Read the paper (PDF)](note/Streaming-AI-short.pdf) · [Proofs on GitHub](PROOF.md) · [Source and bibliography](note/) · [What Lean verifies](VERIFICATION.md)

A stream labels each row of a known Reed–Muller evaluation matrix with one bit. Does each of the two classes determine a codeword uniquely? On the truth table of an $n$-variable Boolean function $f$, this asks whether its algebraic immunity exceeds $d$.

## Main result

For **every fixed positive degree** $d$ and fixed worst-case error $\varepsilon<1/2$, the one-pass space complexity is

$$
\Theta_{d,\varepsilon}(nK)=\Theta_{d,\varepsilon}(n^{d+1})\ \text{bits},
\qquad K=\sum_{i=0}^{d}\binom{n}{i}.
$$

The order may have any distribution independent of the input. The bound holds even when the task is to detect a rank defect of one. Computation time between reads is unrestricted.

The upper bound stores the addresses of independent rows. The lower bound embeds many matrices in the truth table. Changing at most two labels asks for a parity of one column of one matrix. Even though the positions of the data rows depend on their values, a prefix must retain information about a large number of entries. Section 4 accounts explicitly for the information revealed by the locations.

| Setting | Lower bound for fixed error | Reference |
| --- | --- | --- |
| One permutation, fixed $d$ | $S=\Omega_{d,\varepsilon}(n^{d+1})$, tight | Theorems 1 and 6 |
| One permutation repeated $p$ times, $1\le d<n/2$ | $p(S+1)=\Omega_\varepsilon(\binom{n}{d})$ | Theorem 2 |
| Balanced tables at $n=2d+1$, one pass | $S=\Omega_\varepsilon(2^n/\sqrt n)$ | Theorem 2 |
| One permutation repeated $p$ times, $d=1$ | $p(S+1)=\Omega_\varepsilon(n^2)$ | Theorem 12 |

Theorem 2 also covers changing orders with bounded read multiplicity. Corollary 11 isolates the transfer under double transitivity and a local disjointness encoding. The proofs require input-independent schedules. Closing the central gap and obtaining the extra factor of $n$ in the pass–space product for fixed $d\ge2$ remain open here.

## Manuscript and code

| Material | Files |
| --- | --- |
| Current manuscript | [13-page PDF](note/Streaming-AI-short.pdf), [standard LaTeX article](note/Streaming-AI-short.tex), [13 references](note/references.bib) |
| Preprint preparation | [pdfLaTeX and BibTeX source ZIP](note/Streaming-AI-short-arXiv.zip), [metadata](note/arXiv-metadata.txt) |
| Lean 4 | [Local kernel arguments](lean/LocalRank.lean), [dimensions and immunity](lean/Consequences.lean), [parity and indexing equations](lean/Layer.lean) |
| Checks | [Scope and limitations](VERIFICATION.md), [finite tests](checks/), [logs](logs/), [GitHub Actions](.github/workflows/verify.yml) |
| Citation | [CITATION.cff](CITATION.cff), [BibTeX](note/cite-this-work.bib) |

The complete mathematical arguments are in the paper. The Lean project verifies selected results. The entropy, communication, distributional and streaming arguments remain paper proofs.

## Build and check

Use Bash, Git, Python 3.10 or newer, elan and a TeX Live installation with pdfLaTeX, BibTeX, Latin Modern and the recommended LaTeX packages. The Lean toolchain and Mathlib revision are pinned. A fresh build needs network access for these dependencies.

~~~sh
sha256sum -c SHA256SUMS
python3 -B scripts/check_paper.py
bash scripts/build_paper.sh
~~~

The Python script checks the source archive, cross-references and bibliography keys. The build writes the PDF to `build/paper/main.pdf`. To update the tracked PDF and ZIP after a source edit, run `python3 -B scripts/package_note.py`. The source archive consists of `main.tex` and `references.bib`.

~~~sh
(cd lean && lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.Ring Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.Algebra.Field.ZMod Mathlib.Data.Fintype.Powerset Mathlib.Algebra.BigOperators.Ring.Finset)
bash verify.sh
~~~

The second command builds the Lean modules, audits axioms, replays the proofs and runs the Python checks. The finite suites use the standard library and can also be run individually.

~~~sh
python3 -B checks/layers.py
python3 -B checks/transfer.py
python3 -B checks/regression.py
python3 -B checks/placement.py
python3 -B checks/averaging.py
~~~

The [MIT license](LICENSE) applies to this repository. The replay driver retains the [original notice](notices/MCSP136-MIT.txt). Prior material is preserved in [the archive](archive/). The manuscript ends with an AI Disclosure covering research, preparation and feedback on drafts.
