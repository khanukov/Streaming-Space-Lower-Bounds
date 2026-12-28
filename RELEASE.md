# Streaming Space for Spanning Partitions of Reed-Muller and Grassmann Codes

**Dmitry Khanukov** · Version 1.0.0 · Manuscript revision 8 · 28 December 2026

This release archives the 16-page manuscript and its reproducibility materials. The question is whether each of two sets of coordinates of a known linear code determines every codeword.

For generalized Reed–Muller and Grassmann codes, the paper proves a tight one-pass space bound of $\Theta_{d,\varepsilon}(n^{d+1}\log Q)$ bits for fixed degree and error, uniformly in the finite field size. The multipass lower bound assumes the same input-independent permutation on every pass. The paper also gives a binary bound up to the middle degree and a communication bound for detecting one low-rank sum in a list.

## Files

- [Manuscript PDF](https://github.com/khanukov/Streaming-Space-Lower-Bounds/releases/download/v1.0.0/Streaming-AI-short.pdf)
- [LaTeX and BibTeX sources](https://github.com/khanukov/Streaming-Space-Lower-Bounds/releases/download/v1.0.0/Streaming-AI-short-arXiv.zip)
- [Original citation bundled with the release](https://github.com/khanukov/Streaming-Space-Lower-Bounds/releases/download/v1.0.0/cite-this-work.bib)
- [Checksums for the three files](https://github.com/khanukov/Streaming-Space-Lower-Bounds/releases/download/v1.0.0/SHA256SUMS.txt)

For the paper, cite [the Zenodo preprint, revision 8](https://doi.org/10.5281/zenodo.25730014) (CC BY 4.0). The [v1.0.0 verification archive](https://doi.org/10.5281/zenodo.25722651) has a separate DOI and the MIT license. The [updated BibTeX file](note/cite-this-work.bib) contains both citations.

The [versioned source tree](https://github.com/khanukov/Streaming-Space-Lower-Bounds/tree/v1.0.0) contains the proofs, Lean 4 project, 13 Python check suites, recorded outputs and build instructions. Lean verifies selected algebraic statements. The main complexity theorems are proved in the paper. See the [verification map](https://github.com/khanukov/Streaming-Space-Lower-Bounds/blob/v1.0.0/VERIFICATION.md) for the scope of the checks.

This is a research preprint. The manuscript includes a disclosure of AI assistance.
