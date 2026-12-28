# Streaming Space Lower Bounds for Algebraic Immunity

**Dmitry Khanukov** · Research manuscript · 27 December 2026

[Read the revised note (PDF)](note/Streaming-AI-short.pdf) · [Proof on GitHub](PROOF.md) · [Lean source](lean/LocalRank.lean) · [What Lean checks](VERIFICATION.md)

A binary stream partitions the rows of a known Reed–Muller evaluation matrix. Can a codeword be recovered from either part? Equivalently, do both sets of rows have full column rank? The only new data are the row labels. The matrix and the full schedule may be available to the algorithm throughout.

## Result

Let $N=2^n$, $1\le d<n/2$ and $\gamma=1-2\varepsilon>0$ for worst-case error $\varepsilon$. To decide whether the algebraic immunity of a truth table exceeds $d$, an algorithm with $p$ passes over one permutation and $S$ bits of state needs

$$
p(S+1)=\Omega\left(\frac{\gamma^2}{(1+\log_2(1/\gamma))^2}\binom{n}{d}\right).
$$

The permutation may come from any input-independent distribution. For $n=2d+1$ and fixed error below one half, a single pass requires $\Omega_\varepsilon(2^n/\sqrt n)$ bits even on balanced tables. The hard inputs differ by just one dimension of rank.

For an arbitrary input-independent schedule with at most $p$ reads per address, the bound is $4^{tp}p^2(S+1)=\Omega_\varepsilon(\binom{n}{d})$, with $t=1$ for $n\ge 2d+2$ and $t=2$ at $n=2d+1$. Adaptive address selection is outside this model.

## Which version to read

The [10-page note](note/Streaming-AI-short.pdf) focuses on the streaming result. It gives explicit constants in Theorem 1, an elementary proof for the complementary color in Lemma 3 and a fixed-order indexing bound in Section 5. Sections 7–8 average over a single random chunk coloring at each scale. This removes the earlier exponential loss in the inverse advantage and improves the bound for schedules with changing orders.

The [original 14-page manuscript](paper/Streaming-AI.pdf) preserves the earlier proof by self-duality, the original schedule bounds and a separate application to Boolean mask recurrences. Both manuscripts are versions of the same project. The short version is the preferred citation.

| Material | Files |
| --- | --- |
| Revised manuscript | [PDF](note/Streaming-AI-short.pdf), [XeLaTeX](note/Streaming-AI-short.tex), [Theorem 1 in Markdown](PROOF.md) |
| Revised preprint sources | [Source ZIP](note/Streaming-AI-short-arXiv.zip), [submission metadata](note/arXiv-metadata.txt), [nine references](note/references.bib) |
| Formal proofs | [LocalRank.lean](lean/LocalRank.lean), [axiom checks](lean/Audit.lean), [kernel replay](lean/Replay.lean), [verification map](VERIFICATION.md) |
| Finite checks | [Ranks and masks](checks/regression.py), [affine placements](checks/placement.py), [colorings and scales](checks/averaging.py), [logs](logs/) |
| Citation | [CITATION.cff](CITATION.cff), [BibTeX](note/cite-this-work.bib) |
| Earlier version | [Original manuscript, source archive and bibliography](paper/) |

**Verification scope.** Lean checks the coefficient descriptions for both colors and the finite weighted coloring inequality given a communication budget. The information bound, the protocol simulation, the probabilistic analysis and the complete streaming theorem are paper proofs.

### Run locally

Use Bash, Python 3.10+, Git and elan. The Lean 4.19.0 toolchain and Mathlib revision are pinned. A first build needs network access and several GB of disk. Run from the repository root.

```sh
sha256sum -c SHA256SUMS
python3 -B scripts/check_paper.py
(cd lean && lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.Ring)
bash verify.sh
```

The Python tests require only the standard library. They cover 1,053,312 input pairs, 65,736 mask recurrences and all 70 midpoint cuts of the three-dimensional cube and 65,536 layouts of two four-address groups. Only the smaller parameter choices are exhaustive. The tests can be run separately.

```sh
python3 -B checks/regression.py
python3 -B checks/placement.py
python3 -B checks/averaging.py
```

Use a full TeX Live installation with XeLaTeX, unicode-math, fontspec and Latin Modern OpenType fonts to rebuild both papers.

```sh
bash scripts/build_paper.sh
```

The PDFs are written under `build/`. Different TeX versions may change PDF metadata or pagination. Each manuscript has an embedded bibliography. Each arXiv ZIP contains only `main.tex`, identical to the tracked source. The [workflow](.github/workflows/verify.yml) defines separate jobs for finite checks, Lean replay and XeLaTeX.

### Reproducibility and attribution

The [Lean log](logs/lean.txt) records the axiom audit and kernel replay. The replay driver is adapted from an earlier MIT-licensed project by the author. Its [copyright notice](notices/MCSP136-MIT.txt) is retained. The repository carries the [MIT license](LICENSE). See [CITATION.cff](CITATION.cff) for attribution.

OpenAI ChatGPT and Codex contributed to mathematical development, writing, literature searches, verification and software. Both manuscripts include an AI Disclosure. The short version acknowledges feedback on the first draft. This is a research preprint.
