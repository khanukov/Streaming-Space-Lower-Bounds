# Streaming space lower bounds for algebraic immunity

Dmitry Khanukov · Proof of Theorem 1 · 27 December 2026

[Manuscript including the local mask test](paper/Streaming-AI.pdf) · [TeX](paper/Streaming-AI.tex) · [Formalization map](VERIFICATION.md) · [Bibliography](paper/references.bib)

## Statement

Let $f$ be a Boolean function on $n$ bits, with truth-table length $N=2^n$. Work over $\mathbb F_2$ with multilinear representatives. The **algebraic immunity** $\mathrm{AI}(f)$ is the minimum degree of a nonzero polynomial vanishing on all zeros of $f$ or on all ones of $f$.

A randomized algorithm receives bits of the truth table in a sequence of addresses sampled independently of the input. It may know the schedule, its current position, the parameters and its random coins. All retained information about prior observations fits in $S$ bits. Between observations the algorithm can compute without a time bound. Its worst-case error, averaged over the coins and the schedule on each fixed table, is at most $\varepsilon<1/2$.

Fix $1\le d<n/2$ and $p\ge1$. Deciding whether $\mathrm{AI}(f)>d$ requires the following resources.

- For $p$ repetitions of a single permutation, including a randomly sampled permutation,

$$
p(S+1)=\Omega_\varepsilon\left(\binom{n}{d}\right).
$$

- For any input-independent schedule reading each address at most $p$ times,

$$
16^p p^2(S+1)=\Omega_\varepsilon\left(\binom{n}{d}\right).
$$

It suffices to demand correctness on the full-rank inputs and on inputs of immunity exactly $d$ whose degree-$d$ evaluation kernels on zeros and ones have dimensions one and at most one, respectively. For $n=2d+1$ all hard inputs are balanced. The first bound gives $\Omega_\varepsilon(2^n/\sqrt n)$ bits in one pass by Stirling's formula.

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

This proves $\nu(U)=h$. Let $C$ be the column space of $E$. The pointwise product of any two column monomials misses a variable because $2d<n$. Its sum over the cube is zero over $\mathbb F_2$. Consequently $C\subseteq C^\perp$, and equality follows from dimension $N/2$. The orthogonal complement of the projection of $C$ onto $U$ consists exactly of vectors on $U$ whose zero extensions belong to $C^\perp=C$. These are precisely the codewords vanishing on $U^c$. Since evaluation on the full cube is injective, their dimension is $\nu(U^c)$, which equals $|U|-\operatorname{rank}E_U=\nu(U)$. Thus

$$
(\nu(U),\nu(U^c))=(h,h).
$$

### Why the promise holds

For $h=1$ the first kernel is generated by a monomial of degree $d$. A one-dimensional kernel at this cutoff cannot contain a nonzero function of lower degree. Its support would have at least two points since a singleton indicator has degree $n$. Multiplication by a coordinate taking both values on that support would give a second independent kernel element of degree at most $d$. This proves the promised immunity. In both encodings $m\ge\binom{n}{d}/8$. The two ratios to $\binom{n}{d}$ are $(n-d)/n$ and $d(d+1)/(2(2d+1)(2d-1))$.

## 2. An information inequality

The argument uses the cut-and-paste method of [Bar-Yossef, Jayram, Kumar and Sivakumar](https://doi.org/10.1016/j.jcss.2003.11.006). Under $\mu_0$, take independent fair bits $D_i,Z_i$ for each index. A selector $D_i$ gives $Z_i$ to one party and zero to the other. Under $\mu_i$, replace pair $i$ by $(1,1)$ and keep all other laws independent and unchanged. Let $\Delta_i$ denote a protocol's absolute acceptance gap under $\mu_i$ and $\mu_0$.

**Claim.** If the transcript $\Pi$ uses at most $C$ bits including the answer, then $\sum_i\Delta_i^2\le64C$. Independent public randomness is allowed.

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

The conditional disjoint law is a mixture of $P_{00},P_{10},P_{01}$. Its total variation from $P_{11}$ is at most $2\sqrt2(\alpha+\beta)$. Average over the fixed selectors and square. We obtain

$$
\Delta_i^2\le16\,\mathbb E(\alpha^2+\beta^2)\le64 I(Z_i;\Pi\mid D).
$$

The last inequality applies the fair-bit bound for each choice of $D_i$ under $\mu_0$. Conditional independence of the $Z_i$ and entropy subadditivity give $\sum_i I(Z_i;\Pi\mid D)\le I(Z;\Pi\mid D)\le C$ by padding transcripts. Averaging over independent public coins and using convexity of the square proves the claim.

## 3. A distribution independent of the read order

Let $\gamma=1-2\varepsilon$. Place the encoding through an independent uniform invertible affine transformation $\phi$ of the cube. The ranks are preserved, and any two distinct addresses become a uniform ordered pair of distinct images. Indeed, the linear part maps their difference uniformly among nonzero vectors and translation randomizes the first image independently.

Fix $\phi$ and all algorithm coins $\rho$, including the schedule. Let $\delta_i$ be the absolute gap in the algorithm's acceptance probabilities on the resulting encoded inputs under $\mu_i$ and $\mu_0$. Before these choices, correctness holds for each input. Independence and the triangle inequality give

$$
\gamma m\le\mathbb E_{\phi,\rho}\sum_i\delta_i.
$$

There is no need for correctness conditional on any one order.

For this placement and schedule, suppose $B$ indices are discarded. Split the others into at most $R$ groups. Suppose the computation can be simulated for each group with at most $C$ bits of communication including its answer when the parties hold their respective bits in that group and the other inputs are public. For group $G$ sample all outside pairs publicly under their disjoint product law. This is also their independent law under every $\mu_i$ for $i\in G$. The claim gives $\sum_{i\in G}\delta_i^2\le64 C$. Summing and using Cauchy–Schwarz yields

$$
\sum_i\delta_i\le B+8\sqrt{RmC}.
$$

Thus whenever $\mathbb E B\le\gamma m/2$, we have $RC\ge\gamma^2m/256$.

## 4. One order repeated

Divide the permutation into $L=\lceil8/\gamma\rceil$ consecutive chunks as equal as possible, allowing empty chunks. Discard any index having an Alice and a Bob address in the same chunk. For each of at most four cross-party pairs the probability of collision over $\phi$ is at most $(\lceil N/L\rceil-1)/(N-1)\le1/L$. Therefore $\mathbb E B\le\gamma m/2$.

Group the remaining indices by the set of chunks containing their Alice addresses. This gives $R\le2^L$. For each group Alice processes those chunks and Bob processes the rest on every pass. All other inputs are public to this simulation. Pass the state across boundaries and append the output, for $C\le pL(S+1)$. Section 3 gives

$$
p(S+1)\ge\frac{\gamma^2m}{256\cdot 2^L L}.
$$

## 5. Bounded read multiplicity

For a schedule of length at most $pN$, make consecutive chunks of length $b=1+\lfloor\gamma(N-1)/(16p)\rfloor$, with the last possibly shorter. Their number is at most $L=1+\lceil32p^2/\gamma\rceil$. Each address appears at most $p$ times. Given the first image in a cross-party pair, its chunks contain at most $p(b-1)$ other distinct addresses. Hence the probability of conflict is at most $\gamma/16$ for each cross-party pair. At most $\gamma m/4$ indices are discarded in expectation.

Every surviving index touches at most $4p$ chunks, each with an unambiguous owner for that index. A fair independent coloring of the chunks by party respects those assignments with probability at least $2^{-4p}$. With $R=\lceil16^p\ln(4/\gamma)\rceil$ colorings the probability of no match is at most $\gamma/4$. Fix by averaging a list missing at most $\gamma m/4$ more indices. This list depends only on locations.

Group each surviving index by its first successful coloring. Communication is at most $L(S+1)$ bits per simulation. Section 3 now implies $S+1\ge\gamma^2m/(256RL)$. Substituting the bounds on $R,L,m$ proves the second assertion.

This completes Theorem 1. The separate [fixed-order proof, local test, circuit example, and verification limits](paper/Streaming-AI.pdf) appear in Sections 5 and 9–13 of the manuscript. The address choices above are input-independent. The argument gives no lower bound for MCSP.

## Attribution

This text presents the proof in the accompanying manuscript by Dmitry Khanukov. OpenAI ChatGPT and Codex contributed to the mathematical arguments and the preparation of this Markdown version. See the manuscript's AI Disclosure for details.
