# Streaming space lower bounds for algebraic immunity

Dmitry Khanukov · Proof of Theorem 1 · 27 December 2026

[Short manuscript](note/Streaming-AI-short.pdf) · [TeX](note/Streaming-AI-short.tex) · [Formalization map](VERIFICATION.md) · [Bibliography](note/references.bib)

## Statement

Let $f$ be a Boolean function on $n$ bits, with truth-table length $N=2^n$. Work over $\mathbb F_2$ with multilinear representatives. The **algebraic immunity** $\mathrm{AI}(f)$ is the minimum degree of a nonzero polynomial vanishing on all zeros of $f$ or on all ones of $f$.

A randomized algorithm receives bits of the truth table in a sequence of addresses sampled independently of the input. It may know the schedule, its current position, the parameters and its random coins. All retained information about prior observations fits in $S$ bits. Between observations the algorithm can compute without a time bound. Its worst-case error, averaged over the coins and the schedule on each fixed table, is at most $\varepsilon<1/2$.

The address sequence is a word repeated $r$ times. Within the word each address occurs at most $q$ times. Let $1\le d<n/2$, $\gamma=1-2\varepsilon$ and $J=\lceil\log_2(4/\gamma)\rceil$. We use the following parameters.

| Regime | Addresses per party per index $t$ | Number of indices $m$ |
| --- | --- | --- |
| $n\ge 2d+2$ | $1$ | $\binom{n-1}{d}$ |
| $n=2d+1$ | $2$ | $\binom{n-3}{d-1}$ |

**Theorem 1.** Testing $\mathrm{AI}(f)>d$ requires

$$
4^{tq} t^2 q^2 r(S+1) \ge m\max\left\{\frac{\gamma^3}{500},\frac{\gamma^2}{400(J+1)^2}\right\}.
$$

For a permutation repeated $p$ times, set $q=1$ and $r=p$. This gives $p(S+1)=\Omega_\varepsilon(\binom{n}{d})$. For an arbitrary schedule with at most $p$ reads per address, set $q=p$ and $r=1$. This gives $4^{tp}p^2(S+1)=\Omega_\varepsilon(\binom{n}{d})$.

It suffices to demand correctness on full-rank inputs and inputs of immunity exactly $d$ whose degree-$d$ nullities on zeros and ones are $(1,0)$ for $n\ge2d+2$ or $(1,1)$ for $n=2d+1$. In the second case all hard inputs are balanced. The first bound then gives $\Omega_\varepsilon(2^n/\sqrt n)$ bits in one pass by Stirling's formula.

## 1. Two encodings of set intersection

Identify a point with the set of its nonzero coordinates. Let $E$ be the evaluation matrix whose rows are points $X$, columns are subsets $T$ of size at most $d$, and entries are $[T\subseteq X]$. Define

$$
K=\sum_{j=0}^d\binom{n}{j}, \qquad
\nu(U)=K-\operatorname{rank} E_U.
$$

Here $E_U$ keeps just the rows in $U$. Its kernel consists of coefficients of degree-at-most-$d$ polynomials vanishing on $U$. With $U=f^{-1}(0)$, the predicate is exactly $\nu(U)=\nu(U^c)=0$. The rows of the ball of radius $d$ give a square triangular matrix with unit diagonal, in rising order of weight. The complemented ball also has full rank since invertible affine substitutions preserve the degree filtration in both directions.

For two $m$-bit vectors $a,b$, write $h=\sum_i a_i b_i$ as an integer. We construct a table in which each bit of $a$ or $b$ controls at most two addresses, with disjoint address sets for all distinct bits. Call them Alice's and Bob's addresses respectively.

### When $n\ge 2d+2$

Write a point as $(u,z)$ with the first bit $u$ distinguished. Index the inputs by the $m=\binom{n-1}{d}$ sets $T$ of weight $d$ in the remaining coordinates. Both colors at a fixed $z$ are zero below weight $d$ in $z$, and both are one above it. At $z=T$ set $f(0,T)=a_T$ and $f(1,T)=b_T$.

A vanishing polynomial on $U$ has the form $P_0(z)+uP_1(z)$ with degrees at most $d$ and $d-1$. Both components vanish on the radius-$(d-1)$ ball. Triangularity forces $P_1=0$ and eliminates all coefficients of $P_0$ below degree $d$. Evaluation at $T$ now returns its own coefficient, free exactly if $a_T=b_T=1$. Each such monomial vanishes on $U$. The other color contains all points of total weight at least $d+2$, including the complemented radius-$d$ ball. Hence

$$
(\nu(U),\nu(U^c))=(h,0).
$$

### When $n=2d+1$

Reserve three coordinates and index the inputs by the $m=\binom{n-3}{d-1}$ sets $T$ of size $d-1$ on the rest. Reserve the following four points for each index.

$$
P_T=T\cup\{1\},\quad Q_T=T\cup\{2\},\quad
V_T=T\cup\{1,3\},\quad W_T=T\cup\{1,2\}.
$$

Start with $U$ equal to the radius-$d$ ball. Remove $P_T,Q_T$ for every $T$. Insert one of $P_T,Q_T$ and one of $V_T,W_T$ according to the table. Different indices have disjoint groups and each group contributes two points, so $|U|=K=N/2$.

The unchanged rows force every coefficient other than those at $P_T,Q_T$ to vanish. Denote the remaining pair by $p_T,q_T$. A reserved monomial indexed by another ordinary set cannot contribute to a high row for $T$, since all ordinary sets have the same size. Thus $V_T$ evaluates to $p_T$ and $W_T$ to $p_T+q_T$.

| Alice | Bob | Inserted rows | Evaluations set to zero | Free coefficient |
|---|---|---|---|---|
| 0 | 0 | $Q_T,W_T$ | $q_T, p_T+q_T$ | None |
| 0 | 1 | $Q_T,V_T$ | $q_T, p_T$ | None |
| 1 | 0 | $P_T,W_T$ | $p_T, p_T+q_T$ | None |
| 1 | 1 | $P_T,V_T$ | $p_T, p_T$ | $q_T$ |

This proves $\nu(U)=h$. To treat the opposite color flip every bit, denoting the new point by $X^*$. The complemented high-weight half becomes the radius-$d$ ball. Relabel the four reserved rows by

$$
(P'_T,Q'_T,V'_T,W'_T)=(W_T^*,V_T^*,Q_T^*,P_T^*).
$$

In the image of the other color we retain $P'_T$ for $b_T=1$ and $Q'_T$ otherwise. We retain $V'_T$ for $a_T=1$ and $W'_T$ otherwise. Inclusion reverses, so the new high rows have the same incidences with the new low rows. Apply the table with the players exchanged. The free coefficients are those at $Q'_T$ for the same $h$ collisions. Flipping variables acts on coefficients by the involution $c'_S=\sum_{T\supseteq S} c_T$ and preserves the degree bound. Thus

$$
(\nu(U),\nu(U^c))=(h,h).
$$

### Why the promise holds

For $h=1$ the first kernel is generated by a monomial of degree $d$. A one-dimensional kernel at this cutoff cannot contain a nonzero function of lower degree. Its support would have at least two points since a singleton indicator has degree $n$. Multiplication by a coordinate taking both values on that support would give a second independent kernel element of degree at most $d$. This proves the promised immunity. In both encodings $m\ge\binom{n}{d}/8$. The two ratios to $\binom{n}{d}$ are $(n-d)/n$ and $d(d+1)/(2(2d+1)(2d-1))$.

## 2. An information inequality

The argument uses the cut-and-paste method of [Bar-Yossef, Jayram, Kumar and Sivakumar](https://doi.org/10.1016/j.jcss.2003.11.006). Under $\mu_0$, take independent fair bits $D_i,Z_i$ for each index. A selector $D_i$ gives $Z_i$ to one party and zero to the other. Under $\mu_i$, replace pair $i$ by $(1,1)$ and keep all other laws independent and unchanged. Let $\Delta_i$ denote a protocol's absolute acceptance gap under $\mu_i$ and $\mu_0$.

**Claim.** If the transcript $\Pi$ uses at most $C$ bits including the answer, then $\sum_i\Delta_i^2\le25\ln(2)C\le25C$. Independent public randomness is allowed.

**Proof.** First fix the coins. Use the Hellinger distance $H(P,Q)^2=1-\sum_t\sqrt{P(t)Q(t)}$. It is the distance between the square root vectors divided by $\sqrt2$. Cauchy–Schwarz implies $\mathrm{TV}(P,Q)\le\sqrt2H(P,Q)$. For a fair bit with conditional transcript laws $P,Q$, put $M=(P+Q)/2$. Jensen's inequality for the negative natural logarithm gives

$$
D_{\mathrm{KL}}^{\mathrm{nat}}(P\Vert M)
\ge -2\ln \sum_t \sqrt{P(t)M(t)}
\ge 2H(P,M)^2.
$$

The triangle inequality through $M$ and the analogous bound for $Q$ give $H(P,Q)^2\le2\ln(2) I(Z;\Pi)$, with information measured in bits.

Fix $i$ and all selectors other than $D_i$. Let $P_{uv}$ be the transcript distribution with pair $i$ set to $(u,v)$. The remaining inputs of the parties are independent given these selectors. Every transcript has a rectangular preimage because each successive message only constrains the sending party after the previous messages are fixed. Therefore $P_{00}P_{11}=P_{01}P_{10}$ pointwise. Set $\alpha=H(P_{00},P_{10})$ and $\beta=H(P_{00},P_{01})$. Then

$$
H(P_{00},P_{11})=H(P_{01},P_{10})\le\alpha+\beta.
$$

The conditional disjoint law is $P_{00}/2+(P_{10}+P_{01})/4$. Its total variation from $P_{00}$ is at most $\sqrt2(\alpha+\beta)/4$. From $P_{00}$ to $P_{11}$ the bound is $\sqrt2(\alpha+\beta)$. Average the sum of these bounds over the selectors, use Jensen's inequality and $(\alpha+\beta)^2\le2(\alpha^2+\beta^2)$, and obtain

$$
\Delta_i^2\le \frac{25}{4}\mathbb E(\alpha^2+\beta^2)\le25\ln(2) I(Z_i;\Pi\mid D).
$$

The last inequality applies the fair-bit bound for each choice of $D_i$ under $\mu_0$. Conditional independence of the $Z_i$ and entropy subadditivity give $\sum_i I(Z_i;\Pi\mid D)\le I(Z;\Pi\mid D)\le C$ by padding transcripts. Averaging over independent public coins and using convexity of the square proves the claim.

## 3. A distribution independent of the read order

Let $\gamma=1-2\varepsilon$. Place the encoding through an independent uniform invertible affine transformation $\phi$ of the cube. The ranks are preserved, and any two distinct addresses become a uniform ordered pair of distinct images. Indeed, the linear part maps their difference uniformly among nonzero vectors and translation randomizes the first image independently.

Fix $\phi$ and all algorithm coins $\rho$, including the schedule. Let $\delta_i$ be the absolute gap in the algorithm's acceptance probabilities on the resulting encoded inputs under $\mu_i$ and $\mu_0$. Before these choices, correctness holds for each input. Independence and the triangle inequality give

$$
\gamma m\le\mathbb E_{\phi,\rho}\sum_i\delta_i.
$$

There is no need for correctness conditional on any one order.

## 4. One random coloring

Split the base word of length $M\le qN$ into $L\ge1$ consecutive chunks with sizes differing by at most one, allowing empty chunks. Call $i$ bad when a chunk contains both Alice and Bob addresses for $i$. Write $B_L$ for the number of bad indices and put $F=t^2q^2$.

For one cross-party pair, condition on the tape and the image of the first address. At most $q$ chunks contain it. If $M>0$, these chunks cover at most $q(\lceil M/L\rceil-1)$ other distinct addresses. The second image is uniform on $N-1$ points, so the conflict probability is at most $qM/(L(N-1))\le2q^2/L$. An empty word has no conflicts. Sum over at most $t^2$ cross-party pairs per index to get

$$
\mathbb E B_L\le 2Fm/L.
$$

Fix $\phi,\rho$. Let $G$ be any set of good indices determined without the input. Color each chunk independently and uniformly by party, reusing this coloring for every repetition. Keep an index if all the chunks containing any of its addresses have the prescribed owner. Because those prescriptions are compatible and affect at most $2tq$ chunks, each $i\in G$ is kept with probability at least $4^{-tq}$.

For a fixed coloring write $H$ for the retained subset of $G$. Sample every pair outside $H$ publicly and independently according to its disjoint marginal. This is the correct joint outside law under $\mu_0$ and under every $\mu_i$ for $i\in H$, independently of the retained pairs. A chunk owner knows every input needed to run the chunk. Transmitting the state at boundaries and the output costs at most $(rL-1)S+1\le rL(S+1)$ bits. The acceptance gaps on $H$ are exactly the original $\delta_i$.

Apply Section 2 to each coloring and average. The weights $\delta_i^2$ do not depend on the coloring. Independence of retention for different indices is unnecessary.

$$
4^{-tq}\sum_{i\in G}\delta_i^2
\le \mathbb E_H\sum_{i\in H}\delta_i^2\le25rL(S+1).
$$

Put $W=4^{tq}r(S+1)$. Combining Cauchy–Schwarz for each placement and tape with concavity of the square root gives

$$
\mathbb E_{\phi,\rho}\sum_{i\in G}\delta_i
\le\mathbb E_{\phi,\rho}\sqrt{25WL|G|}
\le\sqrt{25WL\,\mathbb E_{\phi,\rho}|G|}.
$$

## 5. Combining scales

**Single scale.** Take $L=\lceil4F/\gamma\rceil\le5F/\gamma$ and let $G$ contain all good indices. Each discarded index costs at most one unit of gap. Their expected total cost is at most $\gamma m/2$. Hence

$$
\gamma m/2\le \sqrt{25WLm}\le \sqrt{125WFm/\gamma}.
$$

This proves $WF\ge\gamma^3m/500$.

**Several scales.** For $j=0,\ldots,J$, use $L_j=F2^j$ chunks. For each placement and tape, assign each index to the first level where it is good. Write $G_j$ for this set at level $j$. Indices good at no level are bad at the last level, so the expected loss from them is at most $2m/2^J\le\gamma m/2$.

At level zero, $\mathbb E|G_0|\le m$. At every later level, $\mathbb E|G_j|\le\mathbb E B_{L_{j-1}}\le4m2^{-j}$. Thus $L_j\mathbb E|G_j|\le4Fm$ at every level. Section 4 applies separately to each of the disjoint groups. The resulting sum is

$$
\gamma m/2\le\sum_{j=0}^J\mathbb E\sum_{i\in G_j}\delta_i
\le (J+1)\sqrt{100WFm}.
$$

This proves $WF\ge\gamma^2m/(400(J+1)^2)$, completing Theorem 1.

See [Section 5 of the short manuscript](note/Streaming-AI-short.pdf) for the separate fixed-order one-pass bound from indexing. The [original manuscript](paper/Streaming-AI.pdf) contains an independent proof for the opposite color by self-duality and the earlier, weaker schedule estimates.

## Attribution

Feedback on the first version suggested using random chunk colorings for a repeated permutation and tightening the mixture estimate. OpenAI ChatGPT and Codex contributed to the mathematical arguments and preparation of this text. The manuscript gives the full disclosure.
