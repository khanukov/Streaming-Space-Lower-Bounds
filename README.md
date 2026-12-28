# Streaming Space Lower Bounds for Algebraic Immunity

**Dmitry Khanukov** · Research manuscript · 27 December 2026

[Read the article (PDF)](paper/Streaming-AI.pdf) · [Read the main proof on GitHub](PROOF.md) · [Lean source](lean/LocalRank.lean) · [What Lean checks](VERIFICATION.md)

A Boolean truth table divides the rows of a fixed Reed–Muller evaluation matrix into two colors. How much memory does a streaming algorithm need to tell whether both colors have full column rank?

## Result

Let the table have $N=2^n$ entries. For $1\le d<n/2$, consider deciding whether the algebraic immunity of the table exceeds $d$. With worst-case error $\varepsilon<1/2$, a randomized algorithm using $S$ state bits and $p$ passes over one repeated order satisfies

$$
p(S+1) = \Omega_\varepsilon\left(\binom{n}{d}\right).
$$

The order can be sampled from any distribution independent of the table. For $n=2d+1$, even balanced tables can require $\Omega_\varepsilon(2^n/\sqrt n)$ bits in one pass. The hard instances differ by a rank defect of just one. A second theorem in the paper gives a linear-time local test for a restricted family of Boolean mask recurrences.

The proof uses a disjointness encoding and a distribution independent of the read order. Adaptive address selection is outside this model. The results do not establish a lower bound for MCSP or separate P and NP.

## Read and verify

| Material | Where to start |
| --- | --- |
| Full mathematical proofs of all results | [14-page article](paper/Streaming-AI.pdf) and [editable XeLaTeX](paper/Streaming-AI.tex) |
| Proof of Theorem 1 in Markdown | [PROOF.md](PROOF.md) |
| Formal proofs of the selected-color kernels and the first-stop argument | [LocalRank.lean](lean/LocalRank.lean), [axiom audit](lean/Audit.lean) and [kernel replay](lean/Replay.lean) |
| Scope of the formalization | [Verification map](VERIFICATION.md) |
| Independent finite tests | [Rank and mask suite](checks/regression.py), [placement suite](checks/placement.py), [reference logs](logs/) |
| Citation records | [CITATION.cff](CITATION.cff), [manuscript BibTeX](paper/cite-this-work.bib), [12 references](paper/references.bib) |
| Preprint preparation | [Source ZIP](paper/Streaming-AI-arXiv.zip) and [metadata](paper/arXiv-metadata.txt) |

The full streaming lower bound is proved in the manuscript. The Lean project verifies its algebraic core and a separate local argument. The information inequalities, probabilistic scheduling, complementary-color proof and machine bounds are proved on paper.

### Run locally

Use Bash, Python 3.10+, Git and elan. The Lean 4.19.0 toolchain and Mathlib revision are pinned. A first build needs network access and several GB of disk. Run from the repository root.

```sh
sha256sum -c SHA256SUMS
python3 -B scripts/check_paper.py
(cd lean && lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.Ring)
bash verify.sh
```

The Python tests require only the standard library. They cover 1,053,312 input pairs, 65,736 mask recurrences and all 70 midpoint cuts of the three-dimensional cube. Only the smaller parameter choices are exhaustive. The tests can be run separately.

```sh
python3 -B checks/regression.py
python3 -B checks/placement.py
```

Use a full TeX Live installation with XeLaTeX, unicode-math, fontspec and Latin Modern OpenType fonts to rebuild the paper.

```sh
bash scripts/build_paper.sh
```

The PDF is written under `build/`. Different TeX versions may change PDF metadata or pagination. The manuscript has an embedded bibliography. The arXiv ZIP contains only `main.tex`, identical to the tracked source. The [workflow](.github/workflows/verify.yml) defines separate jobs for finite checks, Lean replay and XeLaTeX.

### Reproducibility and attribution

The recorded build used locally cached dependencies corresponding to the pinned Lake project. A fresh remote dependency installation is a separate check. The [Lean log](logs/lean.txt) records the axiom allowlist audit of 37 theorem declarations, including generated helpers. The replay method follows the author's [MCSP-136 driver](https://github.com/khanukov/mcsp136/tree/30a15edc88a29eb9881aa68d444a6c9d5b5c7e21). Its [MIT notice](notices/MCSP136-MIT.txt) is retained. The repository carries the [MIT license](LICENSE). See [CITATION.cff](CITATION.cff) for attribution.

OpenAI ChatGPT and Codex contributed to mathematical development, writing, literature searches, verification and software. The manuscript ends with an AI Disclosure. The accompanying metadata describes a research manuscript and makes no claim of journal acceptance.
