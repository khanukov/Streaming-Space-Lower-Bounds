# Streaming space lower bounds for algebraic immunity

Dmitry Khanukov · Proofs of Theorems 1, 2 and 12 · 27 December 2026

[Manuscript](note/Streaming-AI-short.pdf) · [TeX](note/Streaming-AI-short.tex) · [Formalization map](VERIFICATION.md) · [Bibliography](note/references.bib)

## Statement

Let $f$ be a Boolean function on $n$ bits, with truth-table length $N=2^n$. Work over $\mathbb F_2$ with multilinear representatives. The **algebraic immunity** $\mathrm{AI}(f)$ is the minimum degree of a nonzero polynomial vanishing on all zeros of $f$ or on all ones of $f$.

A randomized algorithm receives bits of the truth table in a sequence of addresses sampled independently of the input. It may know the schedule, its current position, the parameters and its random coins. All retained information about prior observations fits in $S$ bits. Between observations the algorithm can compute without a time bound. Its worst-case error, averaged over the coins and the schedule on each fixed table, is at most $\varepsilon<1/2$.

The evaluation matrix has one column for each of the $K=\sum_{i=0}^d\binom{n}{i}$ monomials of degree at most $d$. Its two color classes have full column rank exactly when $\mathrm{AI}(f)>d$.

## Theorem 1. Sharp one-pass space at fixed degree

Fix an integer $d\ge1$ and $0\le\varepsilon<1/2$. For a single permutation
sampled independently of the table, the space complexity of testing
$\mathrm{AI}(f)>d$ with worst-case error at most $\varepsilon$ is

$$
\Theta_{d,\varepsilon}(nK)=\Theta_{d,\varepsilon}(n^{d+1})\quad(n\to\infty).
$$

The lower bound holds on the promise of two full ranks versus a
one-dimensional kernel on the zero set, full rank on the one set and
$\mathrm{AI}(f)=d$.

**Upper bound.** Keep at most $K$ addresses of independent rows per color. To test whether
the incoming row is in the span, enumerate the subsets of the retained
addresses using a $K$-bit counter. Compare the row to each subset sum one
column at a time, recomputing entries by inclusion tests. This takes
$O(n+K)$ additional bits and unrestricted time. Insert the address exactly
when the row is independent. At the end, check both basis sizes.
Alternatively, store all $N$ labels and enumerate coefficient vectors.
Thus $O(\min\{nK,N\})$ bits suffice for all degrees in our range.

### A matrix in every layer

Write $\nu(U)$ for the dimension of the kernel of the evaluation matrix on the set $U$. Identify a point with the set of its nonzero coordinates.

Let $n=a+2k+1$ with $a\ge2d+1$ and $k\ge1$. Write the address as
$(y,z)$ where $y\in\mathbb{F}_2^a$ and $z=(s,x,w)\in\mathbb{F}_2\times\mathbb{F}_2^k\times\mathbb{F}_2^k$.
There are $M=\binom{a}{d-1}$ active layers, indexed by
$\mathcal{T}=\{T\subseteq[a]:|T|=d-1\}$. Let $A_T$ be a binary $k$-by-$k$ matrix
for each $T$. In a given layer we specify the set $U$ of zero labels as
follows. Unspecified labels are one.

- For $|y|\le d-2$ include all $z$. For $|y|=d$ include only $z=0$.

- For $y=T\in\mathcal{T}$ include the two anchors $(0,0,0),(1,0,0)$,
the data rows $(0,e_i,A_T[i,:])$ for $1\le i\le k$, and all probes
$(1,0,e_l)$ for $1\le l\le k$.

This is the default table. A query $(T,j,u)$, with $u\in\mathbb{F}_2^k$, removes
the probe $(1,0,e_j)$ in layer $T$ and includes $(1,u,0)$ there. When
$u=0$ the latter is already an anchor. At most two labels change.

**Lemma 3.** For the queried table the two nullities are

$$
\bigl(\nu(U),\nu(U^c)\bigr)
   = \bigl(1-[u^\top A_T[:,j]=1],\,0\bigr).
$$

If the first is one then $\mathrm{AI}(f)=d$. The default table has both ranks full.

**Proof.** Write a polynomial of degree at most $d$ as
$\sum_{B\subseteq[a],\,|B|\le d}y_B Q_B(z)$, with
$y_B=\prod_{i\in B}y_i$ and $\deg Q_B\le d-|B|$. The complete layers,
in increasing order of weight, force $Q_B=0$ for $|B|\le d-2$.
In an active layer only its own affine polynomial remains. The anchors
eliminate the constant and the coefficient of $s$, leaving
$\alpha^\top x+\beta^\top w$. Data rows force $\alpha=A_T\beta$.
In every unqueried layer the probes give $\beta=0$. In the queried layer
they give $\beta=\lambda e_j$, and the new row gives
$\lambda u^\top A_T[:,j]=0$. Finally, evaluating the weight-$d$ rows at
$z=0$ kills their constant $Q_B$ since each active constant has vanished.
A surviving generator has degree exactly $d$ by its $y_T w_j$ term.
The one set contains the complemented radius-$d$ ball because
$|y|\ge a-d\ge d+1$ there.

**Corollary 4 (a separating order).** If all $s=0$ addresses precede all $s=1$ addresses, one pass requires
$S\ge(1-H_2(\varepsilon))Mk^2$ bits. Here $H_2$ denotes binary entropy.

**Proof.** Choose independent uniform matrices and query $u=e_i$. The first part
depends only on the $Mk^2$ bits of data. Given the midpoint state and the
random tape, one can predict any one of them by choosing the appropriate
suffix. Each conditional bit entropy is at most $H_2(\varepsilon)$, since the
error bit and the prediction determine the true bit. Subadditivity and
the state bound give the claim, the usual indexing argument [Kremer, Nisan and Ron](https://doi.org/10.1007/s000370050018).

### One pass in a random order

A separating cut is unavailable for a general order. The following
estimate quantifies the cost of predicting a parity without knowing
the query at the cut.

**Lemma 5 (predicting a parity).** Let $X$ have any distribution on $\mathbb{F}_2^e$ and let $v$ be independent and
uniform on $\mathbb{F}_2^e$. If a prediction given $v$ has signed advantage
$b=2\Pr[\mathrm{correct}]-1$ for $v^\top X$, then

$$
H(X)\le 1+e(1-b^2).
$$

Independent randomness or extra query bits independent of $(v,X)$ are allowed.

**Proof.** Write $p_x=\Pr[X=x]$. The absolute advantage is at most
$\mathbb{E}_v|\sum_x p_x(-1)^{v^\top x}|$. By Cauchy–Schwarz and orthogonality
of the characters, its square is at most
$\sum_x p_x^2\le\max_x p_x$. Recording whether $X$ equals its most likely
value costs at most one bit of entropy. Otherwise at most $e$ more bits
are needed. This includes the case $e=0$.

**Theorem 6 (finite one-pass bound).** Let $\gamma=1-2\varepsilon>0$. In the parameters of Section 3, take
$L$ initial positions with $\theta=L/N$ and $0<\theta\le\gamma/4$.
For any input-independent distribution on permutations and error at most $\varepsilon$,

$$
S\ \ge\ Mk\left(\frac{\theta k}{2}(\gamma-4\theta)^2-4\right).
$$

**Proof.** Draw all entries of $A=(A_T)_{T\in\mathcal{T}}$ independently and fairly.
Apply an independent uniform invertible affine map $\phi$ to the cube.
Let $R$ contain $\phi$ and all algorithm coins, including the order. Run
the first $L$ observations on the placed default table and let $Z$ be its
state. For each $T$ let $I_T$ be the set of indices of data rows in this
prefix and $e_T=|I_T|$. The side information $D$ consists of these sets
and the complete values of all data rows outside the prefix. Let $X$
list the early rows in canonical order.

### Cost of revealing locations

The address of a row depends on its entries. In particular, conditioning
on the sets $I_T$ need not leave the early rows uniform. Nonetheless, the
sets use $Mk$ bits and, given them, the late values use
$k\sum_T(k-e_T)$ bits. Since $A$ is determined by $(D,X)$ and conversely
$(D,X)$ by $(A,R)$,

$$
H(X\mid R,D,Z)\ge Mk^2-H(D\mid R)-S
 \ge k\sum_T \mathbb{E} e_T-Mk-S .
$$

### A decoder for each column

Fix $T,j$. Draw $u$ uniformly independently of $(A,R)$.
From $R,D,Z$ and $u$ finish the suffix on the queried table and use its acceptance bit to predict the parity in Lemma 3.
The suffix is determined because the zero data addresses outside the
prefix are given, and all other labels there can be reconstructed. Even
if a query changes the prefix, this still defines a prediction. For fixed
$A,T,j,u$, at most two changed addresses can meet the prefix, with
probability at most $2\theta$ by independence of the placement and tape.
On the complement the simulation is exact. The actual algorithm errs
with probability at most $\varepsilon$ averaged over the tape for each fixed
placed input. By a union bound the decoder's error is at most
$\varepsilon+2\theta$ on average.

Write $B=(R,D,Z)$, and let $b_{Tj}(B)$ be the decoder's conditional
signed advantage. Thus $\mathbb{E} b_{Tj}\ge\gamma-4\theta$. Given $B$, the
late part of the parity is known and can be subtracted. The restriction
of $u$ to $I_T$ is uniform and independent of the unknown column
$X_{Tj}$ of length $e_T$. The other coordinates of $u$ are independent
extra randomness. Lemma 5, followed by subadditivity, gives

$$
H(X\mid B)\le Mk+k\sum_T\mathbb{E} e_T
       -\sum_{T,j}\mathbb{E}[e_T b_{Tj}^2].
$$

Combining with the preceding entropy bound yields
$S\ge\sum_{T,j}\mathbb{E}[e_T b_{Tj}^2]-2Mk$.

### Number of early rows

Fix the data and tape, leaving only $\phi$ random. The $k$ data addresses
of a layer are distinct. Their images are pairwise uniform without
replacement, since the affine group is doubly transitive. Thus
$\mathbb{E} e_T=\theta k$ and $\operatorname{Var}(e_T)\le\theta k$ also
unconditionally. Chebyshev gives
$\Pr[e_T<\theta k/2]\le4/(\theta k)$. No independence between the
decoder's success and this count is needed. Since $|b_{Tj}|\le1$,

$$
\mathbb{E}[e_T b_{Tj}^2]\ge\frac{\theta k}2
 \left((\mathbb{E} b_{Tj})^2-\frac4{\theta k}\right)
 \ge\frac{\theta k}2(\gamma-4\theta)^2-2.
$$

Summing proves the finite bound.

**Completion of Theorem 1.** Take $L=\lfloor\gamma N/8\rfloor$, $k=\lfloor n/4\rfloor$ and
$a=n-2k-1$. For fixed $d,\varepsilon$ and sufficiently large $n$,
$a\ge2d+1$, $\theta\ge\gamma/16$ and $M=\Theta_d(n^{d-1})$.
Theorem 6 gives $\Omega_{d,\varepsilon}(n^{d+1})$.
One pass with omissions is covered by appending the missing addresses
and ignoring them.

## Theorem 2. Repeated and bounded-read schedules

For this theorem the address sequence is a word repeated $r$ times. Within the word each address occurs at most $q$ times. Let $1\le d<n/2$, $\gamma=1-2\varepsilon$ and $J=\lceil\log_2(4/\gamma)\rceil$. We use the following parameters.

| Regime | Addresses per party per index $t$ | Number of indices $m$ |
| --- | --- | --- |
| $n\ge 2d+2$ | $1$ | $\binom{n-1}{d}$ |
| $n=2d+1$ | $2$ | $\binom{n-3}{d-1}$ |

**Theorem 2.** Testing $\mathrm{AI}(f)>d$ requires

$$
4^{tq} t^2 q^2 r(S+1) \ge m\max\left\{\frac{\gamma^3}{500},\frac{\gamma^2}{400(J+1)^2}\right\}.
$$

For a permutation repeated $p$ times, set $q=1$ and $r=p$. This gives $p(S+1)=\Omega_\varepsilon(\binom{n}{d})$. For an arbitrary schedule with at most $p$ reads per address, set $q=p$ and $r=1$. This gives $4^{tp}p^2(S+1)=\Omega_\varepsilon(\binom{n}{d})$.

It suffices to demand correctness on full-rank inputs and inputs of immunity exactly $d$ whose degree-$d$ nullities on zeros and ones are $(1,0)$ for $n\ge2d+2$ or $(1,1)$ for $n=2d+1$. In the second case all hard inputs are balanced. The first bound then gives $\Omega_\varepsilon(2^n/\sqrt n)$ bits in one pass by Stirling's formula.

### Two encodings of set intersection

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

The unchanged rows force every coefficient other than those at $P_T,Q_T$ to vanish. Denote the remaining pair by $\xi_T,\eta_T$. A reserved monomial indexed by another ordinary set cannot contribute to a high row for $T$, since all ordinary sets have the same size. Thus $V_T$ evaluates to $\xi_T$ and $W_T$ to $\xi_T+\eta_T$.

| Alice | Bob | Inserted rows | Evaluations set to zero | Free coefficient |
|---|---|---|---|---|
| 0 | 0 | $Q_T,W_T$ | $\eta_T, \xi_T+\eta_T$ | None |
| 0 | 1 | $Q_T,V_T$ | $\eta_T, \xi_T$ | None |
| 1 | 0 | $P_T,W_T$ | $\xi_T, \xi_T+\eta_T$ | None |
| 1 | 1 | $P_T,V_T$ | $\xi_T, \xi_T$ | $\eta_T$ |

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

### An information inequality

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

### A distribution independent of the read order

Let $\gamma=1-2\varepsilon$. Place the encoding through an independent uniform invertible affine transformation $\phi$ of the cube. The ranks are preserved, and any two distinct addresses become a uniform ordered pair of distinct images. Indeed, the linear part maps their difference uniformly among nonzero vectors and translation randomizes the first image independently.

Fix $\phi$ and all algorithm coins $\rho$, including the schedule. Let $\delta_i$ be the absolute gap in the algorithm's acceptance probabilities on the resulting encoded inputs under $\mu_i$ and $\mu_0$. Before these choices, correctness holds for each input. Independence and the triangle inequality give

$$
\gamma m\le\mathbb E_{\phi,\rho}\sum_i\delta_i.
$$

There is no need for correctness conditional on any one order.

### One random coloring

Split the base word of length $M\le qN$ into $L\ge1$ consecutive chunks with sizes differing by at most one, allowing empty chunks. Call $i$ bad when a chunk contains both Alice and Bob addresses for $i$. Write $B_L$ for the number of bad indices and put $F=t^2q^2$.

For one cross-party pair, condition on the tape and the image of the first address. At most $q$ chunks contain it. If $M>0$, these chunks cover at most $q(\lceil M/L\rceil-1)$ other distinct addresses. The second image is uniform on $N-1$ points, so the conflict probability is at most $qM/(L(N-1))\le2q^2/L$. An empty word has no conflicts. Sum over at most $t^2$ cross-party pairs per index to get

$$
\mathbb E B_L\le 2Fm/L.
$$

Fix $\phi,\rho$. Let $G$ be any set of good indices determined without the input. Color each chunk independently and uniformly by party, reusing this coloring for every repetition. Keep an index if all the chunks containing any of its addresses have the prescribed owner. Because those prescriptions are compatible and affect at most $2tq$ chunks, each $i\in G$ is kept with probability at least $4^{-tq}$.

For a fixed coloring write $H$ for the retained subset of $G$. Sample every pair outside $H$ publicly and independently according to its disjoint marginal. This is the correct joint outside law under $\mu_0$ and under every $\mu_i$ for $i\in H$, independently of the retained pairs. A chunk owner knows every input needed to run the chunk. Transmitting the state at boundaries and the output costs at most $(rL-1)S+1\le rL(S+1)$ bits. The acceptance gaps on $H$ are exactly the original $\delta_i$.

Apply the information inequality to each coloring and average. The weights $\delta_i^2$ do not depend on the coloring. Independence of retention for different indices is unnecessary.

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

### Combining scales

**Single scale.** Take $L=\lceil4F/\gamma\rceil\le5F/\gamma$ and let $G$ contain all good indices. Each discarded index costs at most one unit of gap. Their expected total cost is at most $\gamma m/2$. Hence

$$
\gamma m/2\le \sqrt{25WLm}\le \sqrt{125WFm/\gamma}.
$$

This proves $WF\ge\gamma^3m/500$.

**Several scales.** For $j=0,\ldots,J$, use $L_j=F2^j$ chunks. For each placement and tape, assign each index to the first level where it is good. Write $G_j$ for this set at level $j$. Indices good at no level are bad at the last level, so the expected loss from them is at most $2m/2^J\le\gamma m/2$.

At level zero, $\mathbb E|G_0|\le m$. At every later level, $\mathbb E|G_j|\le\mathbb E B_{L_{j-1}}\le4m2^{-j}$. Thus $L_j\mathbb E|G_j|\le4Fm$ at every level. The coloring inequality applies separately to each of the disjoint groups. The resulting sum is

$$
\gamma m/2\le\sum_{j=0}^J\mathbb E\sum_{i\in G_j}\delta_i
\le (J+1)\sqrt{100WFm}.
$$

This proves $WF\ge\gamma^2m/(400(J+1)^2)$, completing Theorem 2. See Section 6 of the manuscript for the separate one-pass bound at a fixed order, and Corollary 11 for the transfer under a doubly transitive group.

## Theorem 12. Degree one with repeated reads

The one-way decoder of Section 4 is unavailable when later
passes can revisit early rows. We give a separate reduction from the
two-party rank problem. The key issue is that the addresses representing
a player's rows may depend on the values of those rows.

**Theorem 12.** For $d=1$ in the model of Section 2,

$$
16^q q^2 r(S+1)=\Omega_\varepsilon(n^2).
$$

In particular $p(S+1)=\Omega_\varepsilon(n^2)$ for one permutation repeated
$p$ times. The same defect-one promise as in Theorem 1 suffices.

**Proof.** We use the following established lower bound. When Alice and Bob hold
binary $\ell$-by-$\ell$ matrices $A,B$ whose sum has rank $\ell$ or
$\ell-1$, any randomized protocol with fixed error below one half uses
$\Omega(\ell^2)$ bits for sufficiently large $\ell$, with a constant
depending on the error [Li et al.](https://arxiv.org/abs/1407.4755), [Sherstov and Storozhenko](https://arxiv.org/abs/2410.20094). This is the consecutive-rank
case of [Theorem 1.1 of the latter paper](https://arxiv.org/pdf/2410.20094). All public random choices below can
be implemented with shared coins.

### Encoding with extra coordinates

Let $k=\lfloor(n-1)/3\rfloor$ and $b=n-2k-1\ge k$. We may assume $n$
large. Write an address as $(s,x,w,v)$ with dimensions $1,k,k,b$. Put
zeros at the origin, the $s$ unit vector and all $b$ unit vectors of $v$.
For $k$-by-$k$ matrices $X,Y$ also put zeros at the $2k$ addresses

$$
(0,e_i,X[i,:],v_i),\qquad (1,e_i,Y[i,:],v'_i)
 \quad (1\le i\le k).
$$

The extra bits $v_i,v'_i$ can be chosen arbitrarily. All other labels are
one. An affine polynomial vanishing on these zeros is
$\alpha^\top x+\beta^\top w$ with $\alpha=X\beta=Y\beta$. Thus its
kernel dimension is $k-\operatorname{rank}(X+Y)$. Since $N-(n+1)>N/2$ for $n\ge4$,
the opposite color has full rank. In the rank-drop case the immunity is
exactly one.

For each defect $\delta\in\{0,1\}$, our reference distribution takes
$D=X+Y$ uniform of rank $k-\delta$, $X$ uniform independently, all
extra bits independent and uniform, and a uniform affine placement
$\phi$ independent of everything else. In particular, the input law
is independent of the algorithm tape.

### Choosing owners

Fix the tape. Append any omitted addresses to the base word, ignoring
them in the computation. Use $L=4q^2$ chunks of nearly equal size as in
Section 8. A coloring classifies each address as Alice only,
Bob only, or mixed according to the owners of all its occurrences.
There is a coloring for which two independent uniform addresses are
exclusively owned by opposite players with probability at least
$\lambda=4^{-q}/2$. Indeed, they are distinct with probability $1-1/N$.
Given distinctness, the chance of sharing a chunk is at most
$2q^2/L=1/2$ by the cross-pair estimate for Theorem 2. Otherwise a random coloring
assigns them opposite exclusive owners with probability at least
$2\cdot4^{-q}$. Average and fix such a coloring using the tape alone.

### Replacing the address classes by independent draws

Let $\pi$ be the proportions of the three classes on the whole cube.
For fixed unpadded data at one slot, let $\pi_\phi$ be the corresponding
proportions among its $2^b$ placed addresses as the extra bits vary.
For each class the empirical proportion is unbiased and has variance
at most $1/(4\cdot 2^b)$ over $\phi$, by sampling pairwise without
replacement. Consequently
$\mathbb{E}_\phi\mathrm{TV}(\pi_\phi,\pi)\le 3\cdot2^{-b/2}/4$.

In the reference law we can first draw the class at each slot and
then choose a uniform extra string realizing that class. Instead draw
all $2k$ classes independently from $\pi$ and use the same conditional
choice of strings. Use a dummy missing row if the specified class has
no realization. Conditional on the tape, placement and matrices, the
original class draws were independent because the extra strings were.
The product variation bound, averaged over the independent placement,
therefore changes the joint law by at most
$(3/2)k2^{-b/2}$. This estimate is for the reference matrices, before any
conditioning on available slots.

### Embedding the communication input

Call a pair of slots split when the two drawn classes give opposite
exclusive owners. The number of split pairs is binomial with mean at
least $\lambda k$. Except with probability at most $4/(\lambda k)$
there are at least $\ell=\lfloor\lambda k/2\rfloor$ split pairs.
Abort on failure. Choose the first $\ell$ of them publicly, and move
these rows to the end for the following display only.

Given inputs $A,B$ with $\operatorname{rank}(A+B)=\ell-\delta$, use the following
distribution for $D$ in place of its independent reference distribution.

$$
D=\begin{pmatrix} I_{k-\ell}&0\\ C&P(A+B)\end{pmatrix}Q,
$$

where $P,Q$ are independent uniform invertible matrices of sizes $\ell,k$,
and $C$ is uniform of size $\ell$ by $k-\ell$, all public. This is
uniform of rank $k-\delta$ conditional on independence of the first
$k-\ell$ rows. For full rank this follows by the right action of $Q$.
For defect one the unique nonzero left relation has a uniform nonzero
last part by $P$, and an independent uniform first part by $C$. For a
fixed relation the right action is transitive on matrices with that
relation and rank $k-1$. Under the unrestricted reference law the
probability of an excluded relation is
$(2^{k-\ell}-1)/(2^k-1)\le 2^{-\ell}$. The replacement thus costs at
most $2^{-\ell}$ in variation for every successful pattern of classes.

For each selected row, split the displayed sum into the two contributions
using $PA$ and $PB$, assigning the known $C$ part to Alice. Multiply
by $Q$ and add the same fresh uniform public row to both contributions.
Place Alice's result in the slot assigned to her and Bob's in the other.
This yields a uniform $X$ conditional on $D$ and the class pattern.
For the unselected pairs $D$ is public, so generate both slots publicly.
Now draw the extra bits conditional on the assigned class, locally for a
private slot and publicly for the others. A missing private row simply
creates no zero. Every actual private zero is visible only in chunks of
its owner. Thus the simulation passes the state at chunk boundaries and
uses at most $rL(S+1)$ communication bits including the answer.

The simulated error on each promised pair is at most

$$
\varepsilon+\tfrac{3}{2} k2^{-b/2}+4/(\lambda k)+2^{-\ell}.
$$

If $\lambda k$ exceeds a sufficiently large constant depending on
$\varepsilon$, this is bounded away from one half. The rank lower bound then
gives $rL(S+1)=\Omega_\varepsilon(\lambda^2 k^2)$.
For smaller $\lambda k$ the claim follows directly from $r(S+1)\ge1$
and $k=\Theta(n)$. This proves the theorem.

## Attribution

The final disclosure in the [paper](note/Streaming-AI-short.pdf) describes the use of ChatGPT and Codex for research and preparation, and feedback from Opus 5.5 and Gemeni Neon. See [the map of results](VERIFICATION.md) for the scope of the formal proofs and finite checks.
