# Streaming Space for Spanning Partitions of Reed-Muller and Grassmann Codes

**Dmitry Khanukov** · Research preprint · Revision 6 · 28 December 2026

[Read the paper](note/Streaming-AI-short.pdf) · [Full proofs on GitHub](PROOF.md) · [Source ZIP](note/Streaming-AI-short-arXiv.zip) · [Verification map](VERIFICATION.md)

A stream assigns each coordinate of a known linear code to one of two receivers. Can each receiver recover every possible codeword? Each input label selects a row of a known matrix. Both classes must span. The algorithm may choose any distribution on reading orders independently of the labels.

## Information sets over finite fields

For each fixed positive $d$, the one-pass space bound in Theorem 15 is

$$
\Theta_{d,\varepsilon}(n^{d+1}\log Q)\ \text{bits}.
$$

This holds for generalized Reed–Muller codes of degree $d$ in $n$ variables and Grassmann codes on $d$-dimensional subspaces of an $n$-space. The constants are uniform over finite fields of order $Q$. A deterministic algorithm attains the bound with polynomially many field operations per label.

The lower bound remains valid when the selected set has exactly the code dimension $D$ in coordinates and its complement is guaranteed to span. A prescribed rank loss from one up to $\lfloor n/(2048d)\rfloor$ suffices. For $p$ passes in the same order the bound on $p(S+1)$ is $\Omega_\varepsilon((n/d)D\log Q)$ for sufficiently large $n/d$ depending on the error, with $n\ge 16d^2$ also required for Grassmann codes.

[Section 9](PROOF.md#9-information-sets-in-two-families-of-codes) gives the transfer condition and both proofs. It is enough that the fraction of possible locations of a fixed row landing in a given class has small variance. For Grassmann codes, two subspaces can have different intersection dimensions. A random change of basis preserves these dimensions. Perturbing **every** basis vector into extra coordinates makes two independent placements within a fiber typically disjoint, allowing comparison with a uniform pair.

## Binary algebraic immunity

For the binary Reed–Muller code, the labels are the truth table of a Boolean function. The two classes span exactly when the algebraic immunity exceeds $d$.

Let $N=2^n$, $K=\sum_{j=0}^d\binom{n}{j}$ and $1\le d<n/2$. Suppose the algorithm makes $p$ passes over the **same permutation**. It can sample that permutation from any distribution independent of the labels. With $S$ bits of state and worst-case error $\varepsilon<1/2$, Theorem 1 gives

$$
p(S+1)=\Omega_{\varepsilon}\left(\frac{n}{d}\binom{n}{d}\right).
$$

For each fixed positive degree the one-pass space complexity is **$\Theta_{d,\varepsilon}(n^{d+1})$ bits**. A deterministic algorithm stores compressed basis addresses and pivot masks in $O(K\log(eN/K))$ bits. Determinant tests use polynomial time in $n,K$ per label. The lower bound permits unlimited computation.

- For $n\ge 2d+2$, detecting a rank defect of one in a single class already requires the stated space. At fixed degree the pass–space bound persists for each prescribed integer defect up to $cn$ for any fixed $0<c<1/2$. Corollary 2 also quantifies the tradeoff for defects contributed by many layers.
- At $n=2d+1$ the inputs may be balanced, with either both ranks full or both deficient by one. The bound is $\Omega_\varepsilon(N/\sqrt n)$ on the product, leaving a factor of order $\sqrt n$ in one pass.
- For changing orders, let a base word containing each address at most $q$ times be repeated $r$ times. Away from the central case the bound becomes $4^q q^3 r(S+1)=\Omega_\varepsilon((n/d)\binom{n}{d})$. The exponent of $q$ drops from three to two when $n/d\ge C_\varepsilon q$. The central version has $16^q q^2$ in place of $4^q q^3$. Adaptive schedules are outside this model.

## Reading the proofs

**For repeated orders** use Sections 3 and 4 plus the local constructions in Sections 5–7. Section 8 is needed only for the stronger bounded-read bounds. Writing $\gamma=1-2\varepsilon$ and $J=\lceil\log_2(4/\gamma)\rceil$, the repeated-order lower bound has an absolute constant times $\gamma^2/(J+1)^3$. When $n/d\ge 2^{19}(J+1)$ the proof gives a factor $\gamma^2$.

**For the separate communication problem** read Section 3 and the elementary disjointness estimate in Section 6. Theorem 5 separates the known single-sum rank results from the cost of testing a list of sums. The case of smaller rank zero uses a constant-bit one-sided equality test.

## Communication and central exchanges

**One low rank among many sums.** Alice and Bob each hold $M$ square matrices over an arbitrary finite field of order $Q$. In Theorem 5 they must distinguish all corresponding sums having rank $R$ from one having rank $m<R$ and the rest rank $R$. For $R\ge2$ and fixed error strictly between zero and one half, the public-coin communication cost is $\Theta_\varepsilon(M(1+m^2\log Q))$. The large-rank part of Lemma 3 specializes Sherstov and Storozhenko, Lemma 3.9 and equations (3.19)–(3.20) in their [full version](https://arxiv.org/abs/2410.20094). The proof of Theorem 5 charges information on the distribution where every sum is full rank in the smaller embedded instance. The constants are uniform in the field size. For variable positive error a single budget of $64(M+\lceil\log(1/\varepsilon)\rceil)$ trials suffices. Sections 4 and 8 use the binary case and handle the dependence of a row's location on its entries.

**Triangular exchanges.** Theorem 11 gives exactly $\binom{2d}{d}/2$ groups for triangular exchanges from the central Hamming ball. The scalar optimum on the two middle layers is known from [Brešar, Kos and Torres, Proposition 4.2](https://doi.org/10.26493/1855-3974.1881.384). The paper encodes binary carries to bound the full matrix and attains the optimum with ones also on the first subdiagonal. For $n=11$ the [certificate](checks/central-11.csv) lists 126 groups on 504 distinct addresses. The optimum applies to the stated exchange construction. The original construction of Lemma 10 retains the exact defect at arbitrary intersection sizes.

## Manuscript and code

| Material | Files |
| --- | --- |
| Current article | [PDF, 34 pages](note/Streaming-AI-short.pdf), [LaTeX](note/Streaming-AI-short.tex), [35 references](note/references.bib) |
| Preprint preparation | [pdfLaTeX and BibTeX archive](note/Streaming-AI-short-arXiv.zip), [metadata](note/arXiv-metadata.txt) |
| Lean 4 | [Local kernels](lean/LocalRank.lean), [dimensions and immunity](lean/Consequences.lean), [one-pass equations](lean/Layer.lean), [matrix transfer](lean/Transfer.lean) |
| Reproduction | [Scope of checks](VERIFICATION.md), [test suites](checks/), [logs](logs/), [GitHub Actions](.github/workflows/verify.yml) |
| Citation | [CITATION.cff](CITATION.cff), [BibTeX](note/cite-this-work.bib) |

The complete proofs are in the paper. Lean checks selected algebraic and averaging statements. Information theory, probability, the protocol simulations and the streaming theorems remain paper proofs. See the final AI Disclosure for the role of AI tools. The [previous revision](https://github.com/khanukov/Streaming-Space-Lower-Bounds/tree/e63028cdd7cc836e2f2e50845f167043c64f8517) is available for comparison. Revision 6 adds the transfer lemma and information-set results in Section 9, expands the literature comparison and moves the elementary proof of Lemma 3 to Appendix C. It keeps the earlier filenames for stable links.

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
