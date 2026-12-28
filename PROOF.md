# Streaming Space for Spanning Partitions of Reed-Muller and Grassmann Codes

**Dmitry Khanukov** · Revision 6 · 28 December 2026

[Typeset article](note/Streaming-AI-short.pdf) · [Source](note/Streaming-AI-short.tex) · [Formalization map](VERIFICATION.md)

## Abstract

<!-- tex-sha256 8eef24069b56d52a96370a403eb9dbba16301f1c0a35049e47cd0d1eee446988 -->

A binary stream assigns each coordinate of a known linear code to
one of two receivers. Can each receiver recover every codeword?
For binary Reed–Muller codes of degree $d$ this asks whether a Boolean
function has algebraic immunity greater than $d$. With $1\le d<n/2$,
$p$ passes in the same order and worst-case error $\varepsilon<1/2$, the
state size $S$ satisfies $p(S+1)=\Omega_\varepsilon((n/d)\binom{n}{d})$.
The algorithm may draw the order from any distribution independent
of the labels. We also give bounds for changing, preselected orders.
At $n=2d+1$ the lower bound holds for balanced tables and leaves a
factor of order $\sqrt n$ in one pass.

For every fixed positive $d$, both degree-$d$ Reed–Muller codes on
$n$ variables and Grassmann codes on $d$-subspaces of an $n$-space
over a field of order $Q$ have one-pass complexity
$\Theta_{d,\varepsilon}(n^{d+1}\log Q)$ bits, uniformly in $Q$.
The lower bound holds when one set has size equal to the code
dimension and its complement is guaranteed to span.

The proof transfers a communication bound to streams in which a row's
entries determine its location. A sampling rule preserves the input
law exactly on all full-rank blocks. For Grassmann codes we obtain the
needed concentration from intersections of random subspaces.
The communication problem asks whether all $M$ matrix sums have rank
$R$ or exactly one has rank $m<R$ and the rest rank $R$. For $R\ge2$
and fixed error strictly between zero and one half we obtain
$\Theta(M(1+m^2\log Q))$ bits by charging information on full-rank
inputs alone in an embedded problem.

## 1. Introduction

Suppose two receivers see complementary sets of coordinates of a linear
codeword. Can each receiver recover the whole codeword, whatever its
value? The answer depends only on the erasure pattern. The generator
matrix can be fixed long before the pattern is known. With one bit per
coordinate identifying the receiver, the task is to check that each
class spans the row matroid of the transposed generator matrix.

This model separates the cost of processing labels from that of storing
a matrix. If the ground set of a represented matroid is known, an
independent subset of each class suffices. Storing an element by its
address takes only $\log N$ bits on a ground set of size $N$. As a point
of comparison, connectivity asks whether an edge set spans a graphic
matroid. Sun and Woodruff [33](note/references.bib) give a tight $\Omega(v\log v)$
bound on $v$ vertices for insertion streams. Our stream visits an entire
known ground set in a prescribed order, including positions whose label
excludes them from the first class. Both classes must span. A lower bound
for insertions in an adversarial order need not apply here.

For a binary Reed–Muller code the coordinate labels are the truth table
of a Boolean function. The two restrictions are determining sets precisely
when the algebraic immunity of the function exceeds the degree cutoff.
This gives a streaming problem associated with a familiar offline
invariant [7, 12](note/references.bib). At every fixed positive degree our lower bound
matches the space for storing basis addresses in one pass. It also gives
a pass–space product lower bound when the order is reused.

#### Beyond binary evaluations

The same one-bit question makes sense for a code over any finite
field of order $Q$. Theorem 15 gives matching one-pass bounds at fixed
degree for both generalized Reed–Muller codes and Grassmann codes.
In the latter case each label describes a subspace and the row
consists of its maximal minors. We can promise that one receiver
gets exactly the dimension of the code in coordinates and the other
can always decode. Thus even verifying a candidate information set
costs as much space, up to constants at fixed degree, as storing
an entire basis by address. More precisely, if the dimension is $D$,
then for fixed error and sufficiently large $n/d$ we prove

$$
p(S+1)=\Omega_\varepsilon((n/d)D\log Q)
$$

for both families, with the additional condition $n\ge16d^2$ for
Grassmann codes. Even a prescribed rank loss between one and
$\lfloor n/(2048d)\rfloor$ suffices. The argument works for growing
fields. On the Grassmannian the ambient dimension is $n$ and the
subspaces have dimension $d$.

#### Which orders are covered

One may scan a table in storage order, choose a permutation in advance,
or shuffle once and reuse the shuffle. We allow every distribution on
permutations independent of the labels, including a point mass and the
uniform distribution. For different preselected orders in successive
passes we treat the concatenation as a single word. The bound then
depends exponentially on the number of reads per address. Under
independent chunk colors a row seen in $q$ different chunks belongs
exclusively to a specified party with probability $2^{-q}$. Reusing
the order reuses those same colors. A new order can introduce new
constraints on every pass. This loss describes the simulation. We do
not know whether changing orders gives a comparable algorithmic saving.
With adaptive reads even the cut into chunks may depend on labels, so
the independence used to place a hard table is lost.

#### A direct sum for matrix rank

Sherstov and Storozhenko [30, Theorems 1.1 and 1.2](note/references.bib) determine the
cost of distinguishing two ranks of a single sum over any finite field.
Li et al. [24](note/references.bib) study, among other questions, a single sum with
many contributors. In Theorem 5 two parties contribute to
*many* sums. Only one may have low rank, and one output bit
suffices. A bound for one sum does not specify the information spent
on blocks that have the high rank.

The large-rank estimate in Lemma 3 is a specialization
of the signed witness in [30](note/references.bib). The key estimate,
Lemma 4, bounds internal information on a specified
full-rank law even when the protocol is only required to be accurate
on average under each of two laws. The proof clips the two likelihood
factors of each transcript and measures the discarded mass on full
inputs. The direct sum uses the embedding of [17, Lemma 15](note/references.bib).
Section 3 and Appendix C give a proof without any
dependence on the number of rounds or an additive logarithm of the
communication cost.

#### Why a transfer is needed

The values in a matrix row determine the address at which it is
encoded. For a randomized order it would be invalid to choose the
difficult table after fixing the algorithm's coins. We add coordinates
that vary the location of a row without changing its linear constraint.
A rule for sampling these coordinates reproduces the reference law
exactly in every full layer. Thus only the defective layer can contribute
error to the main comparison.

#### How an address can contain a private row

Consider a single block of $k$ rows and a fixed cut of the chosen
permutation. If a row value $w$ had just one possible address, the
players might need to know $w$ to decide who can supply it. Instead
give each $w$ many addresses indexed by a padding variable $v$. Suppose
at least a quarter of each such fiber lies on each side. Before seeing
$w$, assign a row to either side with probability $1/4$ each, leaving
probability $1/2$ for a public row. A private row chooses $v$ uniformly
from its side. A public row draws from the unused mass of the uniform
law on $v$. At an address on a side occupying fraction $u$ of the
fiber, the private branch has already used fraction $1/(4u)$ of the
target mass, at most one. The mixture is therefore exactly uniform.

A second issue is that the matrix itself is formed after choosing
which slots are private. The block matrix (10) puts the
two inputs in separate rows. Right multiplication by a random
invertible matrix makes every full-rank output uniform for every
successful assignment of slots. On failure we can simply generate
a full-rank block publicly. This leaves precisely one possible source
of error on the promise, irrespective of the number of blocks.

#### What replaces double transitivity

Lemma 14 isolates a variance condition on the fraction of a
padding fiber landing in a fixed class. It needs no independence across
layers. In the Grassmannian, two points retain their intersection
dimension under the group action. To obtain concentration we perturb
every basis vector of a subspace into extra coordinates. Two independent
perturbations then have zero intersection with high probability, as do
two uniform subspaces. On these pairs the action is transitive.
The extra coordinates disappear from the rank test because the
corresponding exterior coordinates already have fixed basis rows.

#### At the central degree

Both classes must be bases whenever both span. We use exchanges from
the Hamming ball, whose coefficient matrix was studied in [23](note/references.bib).
For the two middle layers its triangular size is known from Grundy
total domination in Kneser graphs [6](note/references.bib). Theorem 11
extends this bound to the entire exchange matrix by encoding binary
carries as set intersections. A recursive ordering attains it with
ones also on the first subdiagonal, which supplies the two-bit test.

#### Reading guide

Section 2 states the results, compares space bounds and
gives a deterministic algorithm. Section 3 can be read
independently for the rank problem, with the elementary communication
estimate in Section 6 for small parameters.
Sections 4–8 prove the binary bounds.
Section 9 extracts the transfer and applies it to both
families over general fields. It uses Sections 3 and 4
and is independent of the central exchange construction.
Appendix A gives a separate one-pass argument with an explicit
constant using parity queries. Appendix B gives shorter
indexing bounds when a fixed permutation is known.

## 2. Model and results

Write $N=2^n$, $\mathcal{X}=\mathbb{F}_2^n$ and $K(n,d)=\sum_{j=0}^d\binom nj$. Identify a point of $\mathcal{X}$ with its set of nonzero coordinates. Polynomials are multilinear representatives modulo $x_i^2=x_i$. Code ranks and Boolean polynomial operations are over $\mathbb{F}_2$. Logarithms have base two unless indicated otherwise. Write $K=K(n,d)$. We give the zero function degree $-\infty$. Put

$$
\mathrm{AI}(f)=\min_{P\ne0}\{\,\deg P: Pf=0\ \text{or}\ P(1+f)=0\,\}.
$$

A nonzero constant has degree zero. The decision problem accepts when $\mathrm{AI}(f)>d$.

#### Access

An algorithm may sample its entire address schedule from any distribution independent of $f$. It receives the addressed bits in sequence. The schedule, observation index, parameters and public randomness may be known for free. Its state between observations takes at most $2^S$ values. All information retained about previous observations must be in that state. Computation between observations is unrestricted. An early stopping state persists to the final observation and is included in this count. Equivalently, one can use a distribution over deterministic layered programs with fixed address schedules. Error on each table is measured over all randomness, including the schedule.

#### Two parameters

The schedule repeats one word of addresses $r\ge1$ times. Within the word each address occurs at most $q\ge1$ times. Both parameters are integers. A repeated permutation has $(q,r)=(1,p)$. Any schedule reading each address at most $p$ times has $(q,r)=(p,1)$, even when the order changes between passes.

The degree-$d$ evaluation matrix $E$ has entry $[T\subseteq x]$ in row $x$
and column $T$ for $|T|\le d$. Write $U=f^{-1}(0)$ and
$\nu(U)=K-\operatorname{rank} E_U$. This is the dimension of the degree-at-most-$d$
polynomials vanishing on $U$. Thus $\mathrm{AI}(f)>d$ iff the nullities on both
colors vanish. The rows of the radius-$d$ ball give a unit triangular
matrix in increasing order of weight. Any invertible affine map preserves
the degree filtration in both directions. In particular, the complemented
ball also has full rank [1](note/references.bib).

### Theorem 1 (Repeated order and bounded reads)

Let $1\le d<n/2$ and $0\le\varepsilon<1/2$. Put
$B_d=\binom{n}{d}$, $x=n/d$, $\gamma=1-2\varepsilon$ and
$J=\lceil\log(4/\gamma)\rceil$. For $p$ passes in the same order,
where the permutation may be chosen randomly and independently of the
input,

$$
p(S+1)=\Omega\left(\frac{\gamma^2}{(J+1)^3}x B_d\right).\tag{1}
$$

A deterministic algorithm uses $O(K\log(eN/K))$ bits in one pass
and polynomial time in $n,K$ per label. For fixed $d\ge1$ and fixed
error the one-pass complexity is $\Theta_{d,\varepsilon}(n^{d+1})$ bits.

For a word of read multiplicity $q$ repeated $r$ times, take
$C_\varepsilon=32(2+\lceil\log(256/\gamma)\rceil)$. Then

$$
4^q q^2 r(S+1)=\Omega\left(\frac{\gamma^3}{(J+1)^2}xB_d\right) \qquad  (x\ge C_\varepsilon q),\tag{2}
$$

$$
4^q q^3 r(S+1)=\Omega\left(\frac{\gamma^3}{(J+1)^2}xB_d\right) \qquad  (n\ge2d+2),\tag{3}
$$

$$
16^q q^2 r(S+1)=\Omega\left(\frac{\gamma^2}{(J+1)^2}B_d\right) \qquad  (n=2d+1).\tag{4}
$$

All four lower bounds have absolute implied constants. They hold
already for distinguishing nullities $(0,0)$ from $(1,0)$ when
$n\ge2d+2$ or $(1,1)$ when $n=2d+1$. In the central case the tables
can be balanced. In each case the negative instances have $\mathrm{AI}(f)=d$.

#### One-pass comparisons at fixed error

Entries in the lower and upper columns suppress constant factors.
The last column compares the bounds proved here. It is an upper bound
on the possible gap in knowledge.

| Range | Lower | Upper | Upper/lower |
| --- | --- | --- | --- |
| Fixed $d\ge1$ | $n^{d+1}$ | $n^{d+1}$ | $O_{d,\varepsilon}(1)$ |
| $1\le d<n/2$ | $xB_d$ | $K\log(eN/K)$ | $O_\varepsilon(d)$ |
| $n=2d+1$ | $N/\sqrt n$ | $N$ | $O_\varepsilon(\sqrt n)$ |

The central row uses $K=N/2$ and the central binomial estimate.
For the general row see Section 2.1. The constants in the
first row need not be uniform in $d$.

#### How the four estimates fit together

Section 4 uses the rank bound of Section 3.
For large $x$ set $k=\lfloor x/16\rfloor$, $\tau=2^{-q}$ and
$H_\varepsilon=8192(J+1)$. The local encodings in Section 5 and
the communication and coloring estimates in Sections 6
and 7 give Theorem 8. Lemma 12 is also used
for the small parameters in Theorem 5.

| Bound | Range | Argument |
| --- | --- | --- |
| (1) | $x\ge64H_\varepsilon$ | Section 4.4 at $q=1$ |
| (1) | $x<64H_\varepsilon$ | Theorem 8 |
| (2) | $k\tau\ge H_\varepsilon$ | Section 4.4 |
| (2) | $k\tau<H_\varepsilon$ | Section 8, two private rows |
| (3) | $x\ge C_\varepsilon q$ or below | (2) or Theorem 8, respectively |
| (4) | $n=2d+1$ | Theorems 8 and 11 |

In particular (1) does not require Section 8 or either
appendix. The two rows for (2) assume $x\ge C_\varepsilon q$.

### Corollary 2 (Larger rank defects)

Fix $d\ge1$ and $0<c<1/2$. For every prescribed integer
$1\le\delta\le cn$, distinguishing $(0,0)$ from $(\delta,0)$
on a repeated permutation requires
$p(S+1)=\Omega_{c,d,\varepsilon}(n^{d+1})$ for $n\ge n_0(c,d,\varepsilon)$.
More generally, there is a constant $\lambda_{c,d}>0$ such that for
all positive integers $g\le\lambda_{c,d} n^{d-1}$ the promise
$(0,0)$ versus $(g\delta,0)$ requires
$p(S+1)=\Omega_{c,d,\varepsilon}(n^{d+1}/g)$.
The same threshold in $n$ can be used throughout. The negative instances still have $\mathrm{AI}(f)=d$.

Theorem 1 permits a distribution on permutations chosen by
the algorithm. When $n=2d+1$ we have $K=N/2$, and the threshold recognizes
maximum immunity. Here (1) gives $\Omega_\varepsilon(N/\sqrt n)$.
At $d=1$, Corollary 2 includes a linear gap in the affine
codimension of the zero set, since the dimension of the vanishing
affine forms on a nonempty set equals its affine codimension.
Taking $g=\Theta_{c,d}(n^{d-1})$ and $\delta=\Theta_c(n)$ in the
corollary gives $\Omega_{c,d,\varepsilon}(n^2)$ for the pass–space product
even at a defect of order $K$.

### 2.1. Storing independent rows by address

For the upper bound the stream contains every address at least once.
For each color retain a set of $m\le K$ row addresses $R$ and $m$ pivot
columns $J$ for which $H=E_{R,J}$ is invertible. Both sets are read in
canonical order. If $m=K$, ignore further rows of this color. Otherwise
consider the incoming row $z$ and each $j\notin J$. Test the determinant of

$$
D_j=\begin{pmatrix}H&E_{R,j}\\ z_J&z_j\end{pmatrix}.
$$

Insert the address and column at the first success. If $m>0$, the unique
candidate representation of $z$ by the retained rows is $z_J H^{-1}$. The
Schur complement tests its residual at $j$. Thus failure at every $j$ means
dependence. For $m=0$ simply look for a nonzero entry. Sorting after insertion
preserves invertibility. At the end, test whether both sets have size $K$.

#### Determinants

Entries can be recomputed from addresses. Build the polynomial
$P_H(t)=\det(I+tH)$ for consecutive leading principal blocks, starting at
$1$. For an $h$-by-$h$ block $H$ enlarged to $D=\left(\begin{matrix} H&v\\w&a\end{matrix}\right)$, the division-free bordering recurrence is

$$
P_D(t)=P_H(t)\left(1+ta+t^2\sum_{i=0}^{h-1}t^i wH^iv\right)
            \pmod {t^{h+2}}.\tag{5}
$$

Indeed, $I+tH$ is invertible over formal series and its inverse is
$\sum_{i\ge0}t^iH^i$ in characteristic two. The Schur complement proves
(5), including singular $H$. This is the Berkowitz recurrence in
reversed polynomial order [3, 31](note/references.bib). The coefficient at index
$h+1$ is $\det D$. Iterate a single row vector by multiplication with $H$,
using two buffers. The vectors and polynomials cost $O(K)$ bits. Each
determinant takes $O(K^4)$ entry evaluations and field operations.
There are at most $K$ candidate columns, hence $O(K^5)$ such operations
per label, with polynomial overhead for address access.

#### Address storage

Use a $K$-bit mask for $J$. Encode sorted addresses by positive gaps, starting
at $-1$. A positive gap $g$ has a prefix code of length
$1+2\lfloor\log g\rfloor$ by writing the binary expansion preceded by one
zero per bit after the leading bit. The gaps sum to at most $N$. Concavity
gives at most $m+2m\log(N/m)=O(K\log(eN/K))$ bits for a nonempty list.
Decode by scanning and rewrite through a second buffer. Columns can be
enumerated by size and lexicographic order in polynomial time per column.
The counters need $O(n+K)$ bits. Since $K\ge n+1$, this proves the claim.

#### Uniform comparison

$K\le\binom{n}{d}(n-d+1)/(n-2d+1)$ by a geometric series, and
$K\ge 2^{2d-1}$ by restricting to $2d$ coordinates. Hence
$K\log(eN/K)=O(n\binom{n}{d})$. The one-pass ratio of upper to lower bounds in Theorem 1 is
at most $O_\varepsilon(d)$ for all degrees. For fixed $d$ the bounds match.
Polynomial time here is a worst-case guarantee, with no claim of fast updates.

#### A faster update when using $O(nK)$ bits

Keep rows and pivot columns in insertion order together with
$P_H(t)=\sum_{i=0}^m c_i t^i$. For $m>0$, $c_m=1$. By Cayley–Hamilton

$$
z_J H^{-1}=\sum_{i=0}^{m-1} c_i\,z_J H^{m-1-i}.
$$

Evaluate by Horner's rule and scan for the first nonzero residual entry
of $z+(z_J H^{-1})E_R$. Append that pivot and the new row, then update
$P_H$ by (5). The empty basis uses an empty coefficient row.
This variant uses $O(K^3)$ matrix-entry evaluations and binary operations
per label in addition to address handling. The compressed variant above instead maintains sorted addresses
and recomputes the coefficients.

### 2.2. Notation by section

Symbols used in the local arguments have the following scope.

| Scope | Quantities |
| --- | --- |
| Streaming | $N$ addresses, $K$ columns, $B_d$ top-degree columns, $S$ bits |
| Schedule | $q$ reads per word, $r$ repetitions, $L$ chunks, $p$ passes |
| Rank | $Q$ field size, $\ell$ matrix order, $R,m$ high and low ranks |
| Transfer | $M$ layers, $k$ slots per layer, $b$ padding bits, $\delta$ nullity |
| Ownership | $\tau=2^{-q}$, $\pi_c$ class fraction, $\rho_c$ flag probability |
| Disjointness | $m$ input pairs, $h$ intersections, $t$ addresses per bit |

## 3. The cost of finding one low rank

Work in this section over an arbitrary finite field $\mathbb F_Q$ of
order $Q$. Section 9 and Appendix C
also work over this field. Alice and Bob
hold lists of matrices and need only one decision bit. If all but one
block are filled in with high-rank inputs, information revealed only on a
low-rank block would not add up across the list. Our first goal is
therefore to lower-bound information under a law supported on full sums.

### 3.1. A signed estimate for rank

Let $G=\mathbb F_Q^{\ell\times\ell}$, with uniform law $U_G$. Let
$\mu_j$ be the law of independent uniform $X,Y$ conditioned on
$X+Y$ having nullity $j$, and write $p_j$ for the probability of
this event before conditioning. Equivalently, draw $X$ uniformly,
draw a uniform sum of the prescribed rank independently, then subtract
$X$ to obtain $Y$. Both marginals are uniform. Let $\delta\ge1$ and
$m=\ell-\delta$. We follow the interpolation approach of
Sherstov and Storozhenko [30, Section 3](note/references.bib). The first estimate below
is a direct consequence of their proof. We give the substitution here
and an elementary derivation of both estimates in Appendix C.

### Lemma 3

If $m\ge96$, there are real weights with $w_0=1$, $-2<w_\delta<0$,
and $\sum_{j\ne0,\delta}|w_j|\le1/128$ such that for real functions on $G$,

$$
\left|\sum_j w_j\,\mathbb{E}_{\mu_j} f(X)g(Y)\right|
 \le Q^{-m^2/32}\|f\|_2\|g\|_2 ,
$$

where the norms use $U_G$. For any $m\ge1$, the weights $w_0=1$,
$w_\delta=-1$, zero elsewhere, give the same inequality with $16/Q$
in place of $Q^{-m^2/32}$.

**Derivation of the first estimate from Sherstov and Storozhenko.**
Use [30, Lemma 3.9 and equations (3.19)–(3.20)](note/references.bib), with numbering
from the full version. Put $h=\lfloor m/4\rfloor$ and substitute

$$
(q,n_{\mathrm{SS}},k_{\mathrm{SS}},\ell_{\mathrm{SS}},m_{\mathrm{SS}})
    =(Q,\ell,m,m-11-h,11).
$$

Here $\ell_{\mathrm{SS}}\ge m/2$ and $\ell_{\mathrm{SS}}+11=m-h\le m<\ell$.
With their rank weights $\varphi$ take $w_j=\varphi(\ell-j)$.
The support lies in $\{0,\delta\}\cup \{\delta+12,\ldots,\delta+11+h\}$. Their moments in $Q^{-r}$
at rank $r=\ell-j$ are precisely the moments in $Q^j$ up to
nonzero rescaling. Once $w_0=1$ is fixed, the $h+1$ moment equations
uniquely determine the other $h+1$ weights by Vandermonde
invertibility. These are the same weights as in Appendix C.
The tail is at most $32Q^{-12}\le1/128$ and the constant moment
gives $|w_\delta+1|\le1/128$.

Put $H(Z)=w_j/p_j$ at nullity $j$. Under normalized Fourier transform,
its coefficient at a frequency of rank $s$ is
$\sum_r\varphi(r)\Gamma_\ell(s,r)$ in the notation of [30](note/references.bib),
since each rank law has total mass one. Negating a frequency to
conjugate the character leaves its rank unchanged. The cited bounds
give zero for $s\le h$ and otherwise at most

$$
128\|\varphi\|_1 Q^{-(m-11-h)(h+1)/2}
 \le 512Q^{-m^2/16}\le Q^{-m^2/32}
$$

in absolute value. Fourier inversion on $H(X+Y)$ and Cauchy–Schwarz
give the assertion. Appendix C provides a self-contained
derivation and proves the second bound, including $1\le m<96$.

### 3.2. Information on full-rank inputs alone

Include all public coins and the answer in the transcript $T$. Private
coins of the two players are independent. Define the internal information
of a protocol under $\mu$ by

$$
\operatorname{IC}_\mu(T)=I_\mu(X;T\mid Y)+I_\mu(Y;T\mid X).
$$

By the chain rule, including input-independent public coins here is
equivalent to conditioning both mutual informations on those coins.

### Lemma 4

Suppose a bounded-communication protocol distinguishes $\mu_0$ from
$\mu_\delta$ with error at most $1/8$ under each law. If $m=\ell-\delta \ge96$ and $\delta\ge1$, then $\operatorname{IC}_{\mu_0}(T)\ge m^2\log Q/256$. If $m\ge1$ and $\log Q\ge128$, the cost is at least
$(\log Q)/16$.

**Proof.** Use Lemma 3 with bound $2^{-\lambda}$, where
$\lambda=m^2\log Q/32$ in the first case and $\lambda=(\log Q)/2$
in the second, since $16/Q\le Q^{-1/2}$ there. In both cases
$\lambda\ge64$. We will prove a lower bound of $\lambda/8$.

#### Clipping a leaf

For finite inputs and bounded communication we may group random tapes
by their induced strategies. Complete the protocol on inputs off the
promise, truncating at the cost bound with a fixed answer if needed.
No correctness is required there. This lets us normalize each leaf
against *independent* uniform inputs. Conditional on public coins,
reaching a fixed leaf imposes one condition on each private tape given
that player's input. Independence yields a factorization

$$
\Pr[T=t\mid x,y]=q_t f_t(x)g_t(y).
$$

Here $q_t$ is the leaf mass including its public coins under independent
uniform inputs. Divide each nonnegative factor by its own uniform
mean to get $\mathbb{E} f_t=\mathbb{E} g_t=1$, absorbing the means into $q_t$.
Leaves of zero mass can be dropped.

Set $s=\lfloor\lambda/2\rfloor$ and clip each factor at $2^s$, writing
$\bar f_t,\bar g_t$ for the resulting functions. Their uniform norms
are at most $2^{s/2}$ since their means are at most one. If $\mathcal A$
is the set of leaves accepting the full-rank answer, put

$$
a_j=\sum_{t\in\mathcal A} q_t
          \mathbb{E}_{\mu_j}\bar f_t(X)\bar g_t(Y).
$$

These are subprobabilities bounded by actual acceptance even off the
promise. The signed estimate and $\sum_t q_t=1$ give

$$
a_0\le 2a_\delta+1/128+2^{s-\lambda}
       \le 1/4+1/128+2^{-\lambda/2}.
$$

#### Charging the discarded mass

Under the actual law $P$ of $(X,Y,T)$ on $\mu_0$, acceptance is at
least $7/8$. Clipping leaves a term unchanged unless the event
$E=\{f_T(X)>2^s\ \text{or}\ g_T(Y)>2^s\}$ occurs. Thus
$P(E)\ge7/8-a_0\ge1/2$. Compare with
$P_* = U_G\otimes U_G\otimes P_T$, using the actual transcript
marginal on full inputs. Markov's inequality at each leaf gives
$P_*(E)\le2^{1-s}$. By binary data processing, in bits,

$$
D_{\mathrm{KL}}(P\Vert P_*)\ge P(E)\log(1/P_*(E))-1\ge(s-1)/2-1.
$$

The input marginals under $\mu_0$ are uniform, and the joint density
relative to their product is $1/p_0$ throughout its support. Hence
$I_{\mu_0}(X;Y)=\log(1/p_0)\le2$. The divergence on the left equals
$I_{\mu_0}(XY;T)+I_{\mu_0}(X;Y)$. Finally the chain rule gives

$$
\operatorname{IC}_{\mu_0}(T)
 =I(XY;T)-I(X;Y)+I(X;Y\mid T)
 \ge(s-1)/2-5\ge\lambda/8.
$$

### Theorem 5 (One low rank among many sums)

Each player holds $M\ge1$ square matrices of order $\ell$ over
$\mathbb F_Q$. Fix $0\le m<R\le\ell$ and $R\ge2$. Decide whether
every corresponding sum has rank $R$, or exactly one has rank $m$
and the others rank $R$. For fixed $0<\varepsilon<1/2$ the worst-case
public-coin communication complexity in bits is

$$
\Theta_\varepsilon\big(M(1+m^2\log Q)\big).
$$

The implicit constants are independent of the field. More explicitly
the lower bound is $\Omega((1-2\varepsilon)^2 M(1+m^2\log Q))$, valid also
at zero error. The upper bound for positive error is
$O((M+\log(1/\varepsilon))(1+m^2\log Q))$.

**Proof.**

#### Embedding a block

For the lower bound it suffices to prove the case $R=\ell$. A smaller
instance of order $R$ embeds by adding zero rows and columns.
Set $\delta=\ell-m$. First suppose $m\ge96$ or both $m\ge1$ and
$\log Q\ge128$. Run a protocol of cost $C$ independently
$O((1-2\varepsilon)^{-2})$ times and take a majority, reducing worst-case
error to $1/8$. This follows, for example, by applying Chebyshev to
the number of successes in an odd number of trials at least
$8/(1-2\varepsilon)^2$. We include the final answer in the cost. Denote
the amplified transcript by $T$.

Under $\mu_0^{\otimes M}$ embed a single input at position $i$.
Publicly sample $X_{<i}$ and $Y_{>i}$ from their respective marginals.
Bob privately draws $Y_{<i}$ conditional on $X_{<i}$, while Alice
privately draws $X_{>i}$ conditional on $Y_{>i}$. Use independent
randomness in different blocks and for the amplified protocol.
On $\mu_0$ in the embedded block the input has exactly the all-full
product law. On $\mu_\delta$ it has a low rank only in block $i$.
The worst-case error guarantee therefore gives error at most $1/8$
under each of these two laws.

#### Adding up the costs

The extra public data are independent of the embedded pair. Under
the all-full law the embedded Alice term is therefore

$$
I(X_i;T\mid Y_i,X_{<i},Y_{>i})
 \le I(X_i;T\mid Y^M,X_{<i}).
$$

To see this, first append $Y_{<i}$ to $T$. It is independent of
$X_i$ conditional on the original conditioning variables, so the
chain rule moves it to the conditioning at zero cost. The corresponding
Bob term is at most $I(Y_i;T\mid X^M,Y_{>i})$ by appending $X_{>i}$.
Summing in opposite orders gives at most
$I(X^M;T\mid Y^M)+I(Y^M;T\mid X^M)$, at most twice the amplified
communication cost by conditioning on public coins. Lemma 4
charges $\Omega(1+m^2\log Q)$ per block. For $1\le m<96$ in this
argument the missing factor $m^2$ is bounded by $95^2$.

#### Rank zero and bounded parameters

It remains to prove $\Omega((1-2\varepsilon)^2 M)$ when $m=0$, or when
$m<96$ and $\log Q<128$. Encode one pair of bits in each block.
For inputs $00,01,10,11$ realize the sums
$I,P,D,P+D-I$ using Alice's choices $0,D-I$ and Bob's $I,P$.
Take both $P,D$ equal to the identity outside the indicated subspace.
If $Q>2$, on a $\delta$-space set $P=aI$, $D=(1-a)I$ with
$a\notin\{0,1\}$. For $Q=2$ and $\delta\ge2$, on this space use a
direct sum $P$ of companion matrices of $x^2+x+1$ and $x^3+x+1$,
and $D=I+P$. Every integer at least two is a sum of twos and threes.
Neither polynomial vanishes at zero or one. When $Q=2$ and $\delta=1$,
on the first two coordinates use instead
$P=\left(\begin{matrix}0&1\\1&0\end{matrix}\right)$ and
$D=\left(\begin{matrix}1&1\\0&1\end{matrix}\right)$.
In each case $P,D$ are invertible and only the last sum loses rank,
by exactly $\delta$. Lemma 12 below applies to the resulting
unique-intersection problem with each acceptance gap at least $1-2\varepsilon$.

#### Upper bound with one budget

Set $s=m+1$. Test a sum $Z$ with fresh independent uniform matrices
$L,H$ of sizes $s\times\ell,\ell\times s$. At rank at most $m$,
$LZH$ is always singular. At rank at least $R$, the columns of $ZH$
are independent uniform samples in the image of $Z$. With probability
greater than $1/4$ they are linearly independent. Then $LZH$ is a
uniform square matrix, invertible with probability greater than $1/4$.
For $m\ge1$, Alice sends her contribution to $LZH$ and Bob reports
invertibility. For $m=0$ the contributions are scalars. Publicly color
the field elements independently with fair bits. Alice sends the color
of her scalar and Bob reports whether it differs from the color of
the negative of his. This never certifies a zero sum and certifies a
nonzero scalar with probability $1/2$.

Each trial costs $O(1+m^2\log Q)$ bits and succeeds on a high block
with probability at least $1/32$. Move to the next block at the first
success. Accept only if all blocks are certified within
$D=64(M+\lceil\log(1/\varepsilon)\rceil)$ trials. A low block can never be
certified. On an all-high input let $Z$ count successes in $D$ trials,
counting every trial after completion as a success. Conditional on any
history, the next success indicator $I$ has
$\mathbb{E}[2^{-I}\mid\text{history}]\le 1-1/64$. Iterating and applying
Markov's inequality gives

$$
\Pr[Z<M]\le 2^M\mathbb{E} 2^{-Z}\le 2^M(1-1/64)^D
 \le 2^{M-D/64}\le\varepsilon.
$$

This is a single budget for the list, with no union bound over blocks.

The binary scalar case explains the restriction on $R$. At
$Q=2,\ell=R=1,m=0$, the parity of all sums distinguishes one zero
from no zeros with constant communication. For $Q>2$ the proof also
covers $R=1$.

#### Several low ranks

For $1\le h\le M$, distinguishing all ranks at least $R$ from at
least $h$ ranks at most $m$ costs $\Theta_\varepsilon((M/h)(1+m^2\log Q))$.
Repeat each of $\lfloor M/h\rfloor$ blocks $h$ times and pad with
known high ranks for the lower bound. For the upper bound sample
$\lceil(M/h)\ln(2/\varepsilon)\rceil$ blocks uniformly with replacement.
The chance of missing all low ranks on a negative input is at most
$\varepsilon/2$. The budgeted test at error $\varepsilon/2$ accepts the all-high
case with probability at least $1-\varepsilon/2$. Any sampled low rank
prevents completion.

## 4. From sums of matrices to a stream

Through Section 8 the field is $\mathbb{F}_2$. We first prove the bound when each
matrix has many rows relative to
$2^q$. The sparse case of Section 8 will use the same table
and the same sampling rule.

### 4.1. A matrix in each active layer

Take $n=a+k+b$ with $a\ge 2d+1$ and $b=2k$ unless stated otherwise. An address is $(y,w,v)$
with block lengths $a,k,b$. There are $M=\binom a{d-1}$ active layers
$T\subseteq[a]$ of size $d-1$, each carrying a binary $k$-by-$k$ matrix
$D_T$. Specify the zero set $U$ by the following rules.

- At $|y|\le d-2$ include all $(w,v)$. At $|y|=d$ include
only $(0,0)$. Include nothing at $|y|>d$.
- At $y=T$ include $(0,0)$ and $(0,e_j)$ for all $b$ padding
coordinates. Also include $(D_T[i,:],v_{Ti})$ for $1\le i\le k$.
Each $v_{Ti}\in\mathbb{F}_2^b$ is arbitrary.

The $k$ row indices within a layer are called slots. The payload of
slot $i$ is $w=D_T[i,:]$. We take a union of points. Even two identical
rows with the same padding impose exactly the intended equations.

### Lemma 6

For all choices of the matrices and padding,

$$
\nu(U)=\sum_T(k-\operatorname{rank} D_T),\qquad \nu(U^c)=0 .
$$

Every nonzero polynomial in the first kernel has degree exactly $d$.

**Proof.** Expand $P=\sum_{|I|\le d} y_I Q_I(w,v)$ where $y_I=\prod_{j\in I}y_j$
and $\deg Q_I\le d-|I|$. Evaluating the complete layers in increasing
weight forces $Q_I=0$ for $|I|\le d-2$. In an active layer only its
own affine polynomial remains. The origin and padding unit vectors
leave $\beta_T^\top w$. Thus the remaining conditions are
$D_T\beta_T=0$. At weight $d$ evaluation at $(0,0)$ kills the remaining
constants. These equations also suffice. A nonzero coefficient of
$\beta_T$ gives a degree-$d$ term $y_T w_j$. The one set contains the
complemented ball of radius $d$, since $a-d\ge d+1$.

#### Reference law

Specify in advance either all matrices full or one fixed layer of
nullity $\delta$ and all others full. Draw matrices independently and
uniformly at the specified ranks, and draw all padding strings uniformly
and independently. Apply a uniform invertible affine permutation $\phi$
of the whole cube. This law is independent of the algorithm tape.
Later we will also use a reference law conditioned on a particular
left relation in the defective layer, chosen independently of the tape.

### 4.2. Assigning chunks to two players

Let $\gamma=1-2\varepsilon$, $\tau=2^{-q}$ and $L\ge16q^2$.
Use $L=16q^2$ in Section 4.4.
Fix the tape, append omitted addresses to the base word ignoring them
in the computation, and divide the resulting word into $L$ consecutive
chunks of nearly equal lengths, allowing empty chunks. All repetitions
use the same partition. For a uniform pair of distinct addresses the chance
of a common chunk is at most $2q^2/L$. Indeed the first touches at most
$q$ chunks with at most $q(\lceil qN/L\rceil-1)$ other distinct addresses
in total. Divide by $N-1$.

Color chunks independently and fairly for Alice or Bob.
For an address touching $h$ distinct chunks add $q-h$ fair auxiliary
colors specific to that address, independent across addresses.
Give it class $A$ or $B$ if all $q$ colors agree on the corresponding
owner, and class $*$ otherwise. Each exclusive address is seen only by
its owner. A mixed address will require only public data. Write
$\pi_A,\pi_B$ for the fractions of all addresses having the two
exclusive classes. Over this coloring,

$$
\mathbb{E}\pi_A=\mathbb{E}\pi_B=\tau,\qquad
 \tfrac12\tau^2\le\mathbb{E}(\pi_A\pi_B)\le\tau^2.\tag{6}
$$

Indeed a fixed ordered address pair has opposite specified exclusive
classes with probability $\tau^2$ if it touches disjoint chunk sets,
zero otherwise. For two independent uniform addresses the probability
of disjointness is at least $(1-1/N)(1-2q^2/L)\ge1/2$.

Consequently some coloring has both fractions at least $\tau/8$.
Otherwise $\pi_A\pi_B\le(\tau/8)(\pi_A+\pi_B)$ everywhere, contrary
to (6). For Section 4.4 fix the first such coloring
in a prescribed enumeration. This is a deterministic function of
the tape. The fractions $\pi_A,\pi_B$ are determined before $\phi$
is drawn. In Section 8 we instead average the coloring.

### 4.3. Sampling without knowledge of a private row

Fix the tape, coloring and placement. In layer $T$ let $p_c(w)$ be
the proportion of paddings $v$ for which $\phi(T,w,v)$ has exclusive
class $c$, for $c=A,B$. Choose public numbers
$0\le\rho_c\le\min_w p_c(w)$ separately for each layer.
Before embedding any matrix rows, assign each slot in the layer an
independent public flag $A,B,*$ with probabilities
$\rho_A,\rho_B,1-\rho_A-\rho_B$.

Given the payload $w$, a slot flagged $c=A,B$ uses a uniform padding
among those giving class $c$. If its flag is $*$ the payload will be
public, and the padding is drawn from the residual law

$$
\Pr[v\mid *,w]=
 \frac{2^{-b}}{1-\rho_A-\rho_B}
 \left(1-\sum_{c=A,B}[\phi(T,w,v)\text{ has class }c]\,
                  \frac{\rho_c}{p_c(w)}\right).\tag{7}
$$

Interpret $0/0$ as zero and omit zero-probability flags.
The classes are disjoint, so the weights are nonnegative. Summing the
numerator over $v$ gives the denominator. Mixing over the three flags
recovers uniform padding exactly for each fixed payload. Thus whenever
the matrix law is independent of the flags, forgetting them recovers
independent uniform padding for the whole layer.

Call the layer regular when $p_c(w)\ge\pi_c/2$ for both classes and
all $w$. For fixed tape and coloring, over the independent $\phi$,

$$
\mathbb{E} p_c(w)=\pi_c,\qquad
 \mathrm{Var}(p_c(w))\le \pi_c 2^{-b},\qquad
 \Pr[\text{irregular}]\le 4\,2^{k-b}\!\!\sum_{c:\pi_c>0}1/\pi_c.\tag{8}
$$

The first two estimates follow from pairwise uniform sampling without
replacement under the affine group. Chebyshev and a union bound over
$2^k$ payloads and both classes give the third. If $\pi_c=0$, then $p_c(w)=0$
for every $w$, so its regularity condition is automatic and $\rho_c=0$.

#### Simulation cost

All public points are known to both players. A hidden point of a player
occurs only in that player's chunks. At any address it suffices to test
membership in the union of the public points and the current player's
points, even if some coincide. Passing the state at chunk boundaries
and the answer at the end costs at most $rL(S+1)$ bits.

### 4.4. Embedding two independently selected groups of rows

Fix a coloring with both fractions at least $\tau/8$ before the
placement. On regular layers set $\rho_A=\rho_B=\tau/16$, and on
irregular layers set both to zero. Put
$\ell=\lfloor k\tau/32\rfloor$. In a specified layer each owner has
at least $\ell$ flags except with probability at most

$$
64\,2^{-k}/\tau+2\exp(-k\tau/128).\tag{9}
$$

Use (8) for the first term. Given a regular layer each
flag count $Z$ is binomial of mean $\mu=k\tau/16$. As
$\mathbb{E} 2^{-Z}\le\exp(-\mu/2)$, Markov's inequality bounds
$\Pr[Z\le\mu/2]$ by $\exp(-(1-\ln 2)\mu/2)\le\exp(-\mu/8)$.
Sum over the two owners.
We select the first $\ell$ slots for each player independently of
the matrix entries. There is no prescribed matching of slot pairs.

Take the inputs $A,B$ of one block of Theorem 5.
If either count is insufficient, generate an independent full-rank
matrix publicly for this layer. Otherwise order the public slots
first and the selected Alice and Bob slots last, undoing this ordering
after the next display. Write $h=k-2\ell$. Use fresh independent
public uniform $G_A,G_B\in\mathrm{GL}_\ell(\mathbb{F}_2)$, $G_0\in\mathrm{GL}_k(\mathbb{F}_2)$ and independent
uniform rectangular $C,E_0\in\mathbb{F}_2^{\ell\times h}$. Place the rows of

$$
D=\begin{pmatrix}
 I_h&0&0\\
 C&G_A&G_A A\\
 E_0&G_B&G_B B
 \end{pmatrix}G_0 .\tag{10}
$$

Only the middle rows require Alice's input and only the last rows
require Bob's. All unselected slots are public regardless of their flags.

### Lemma 7

The nullity of (10) equals that of $A+B$. Its law for full
rank is uniform. For nullity $\delta>0$ its distance in total variation
from the uniform rank-$(k-\delta)$ law is at most $2^{1+\delta-\ell}$.
These assertions hold conditional on every successful pattern of flags.

**Proof.** Before the change of variables by $G_0$ the right kernel consists of
$(0,Ay,y)$ with $(A+B)y=0$. For full rank right multiplication makes
the law uniform. For the other case let $W$ be the left kernel of $A+B$.
Before multiplying by $G_0$ each left relation has the form

$$
(uG_A^{-1}C+uG_B^{-1}E_0,\ uG_A^{-1},\ uG_B^{-1})\qquad(u\in W).
$$

The two maps on $W$ into the last two coordinate blocks are independent
uniform injections, by extension of bases. Conditional on them, the
first component is a uniform linear map into $\mathbb{F}_2^h$, since the restriction
of the random map $C$ to the first image is uniform. Thus the relation
space is uniform among $\delta$-spaces projecting injectively onto
their images in both selected blocks. Indeed each such space has exactly
$|\mathrm{GL}_\delta(\mathbb{F}_2)|$ parametrizations by $W$.

For clarity, two matrices $D_1,D_2$ with the same left kernel are
related by right multiplication. On the row space of $D_1$ the rule
$uD_1\mapsto uD_2$ is well-defined and bijective by equality of the
kernels. Extend this linear isomorphism to the whole ambient row
space by completing bases. It is represented by an invertible matrix
on the right. This proves transitivity, and every fiber of the group
action is a coset of a stabilizer. A uniform right multiplier therefore
gives the uniform law conditional on the left kernel.

A uniform $\delta$-space fails a given injectivity condition with probability
at most the expected number of its nonzero vectors vanishing in that block,

$$
(2^\delta-1)\frac{2^{k-\ell}-1}{2^k-1}\le 2^{\delta-\ell}.
$$

Sum over the two blocks. Conditioning on the two injectivity conditions
costs precisely their combined failure probability in total variation.

#### What has to be coupled

### Lemma 7a (Error in one layer)

Fix a promised communication input before drawing the algorithm tape.
Augment the reference experiment with the same flag sampling and
conditional padding rule (7) as the simulation. Conditional
on the tape, coloring, placement and flags, the two laws of matrices
and paddings agree in every full layer.
In a defective layer with enough flags the conditional distance is at
most $2^{1+\delta-\ell}$. The total variation distance between the joint
laws of the tape and table is at most the right side of (9)
plus $2^{1+\delta-\ell}$.

**Proof.** Couple the two experiments by drawing the same tape, coloring,
placement and flags. On the reference side, draw the matrices at the
prescribed ranks independently of these choices. Apply the conditional
padding rules on both sides. Forgetting the flags on the reference side
recovers the original table law by (7). In particular this
table is independent of the tape, even though the auxiliary flags are not.

Condition on the shared choices. Given the communication input, the
matrix randomizations are independent across layers. In a full layer
Lemma 7 gives exactly the uniform full law on success, and the
public fallback gives this law on failure. Identical matrices can then
use identical conditional padding. The defective index, if present,
is fixed in advance. On success in that layer use Lemma 7
and contraction under the common padding rule. On failure use the
trivial bound one. Only after averaging over the shared choices do we
use (9) for the failure probability. Taking unions of points
and applying the common placement cannot increase the distance.

The reference table always has the promised answer. Thus the error
of the simulation is at most

$$
\varepsilon+64\,2^{-k}/\tau+2\exp(-k\tau/128)+2^{1+\delta-\ell}.\tag{11}
$$

Set $H_\varepsilon=8192(J+1)$ with $J=\lceil\log(4/\gamma)\rceil$.
If $k\tau\ge H_\varepsilon$, then $\ell\ge256(J+1)$. For $1\le\delta\le\ell/2$
each extra term is at most $\gamma/16$. Indeed $1/\tau\le k$,
$k2^{-k}\le2^{-k/2}$ for $k\ge4$, and $2^{-J}\le\gamma/4$.
For the second term after $\varepsilon$ use $\exp(-k\tau/128)\le2^{-64(J+1)}$.
Hence the effective advantage is at least $\gamma/2$.
Apply Theorem 5 with $Q=2$, $R=\ell$ and $m=\ell-\delta$.
As $\ell=\Theta(k\tau)$ in this range and $L=16q^2$, we get

$$
rL(S+1)=\Omega(\gamma^2 M\ell^2)
         =\Omega(\gamma^2 Mk^2\tau^2).\tag{12}
$$

#### Parameters

For $x=n/d\ge32$ take $k=\lfloor x/16\rfloor$ and $a=n-3k$.
Then $a\ge2d+1$, $k\ge n/(32d)$ and

$$
M\ge\left(1-\frac{3k(d-1)}n\right)\binom n{d-1}
 \ge\frac{d}{2n}\binom{n}{d} .\tag{13}
$$

The first bound is a union bound for a uniform $(d-1)$-set to meet
one of the excluded coordinates. For the second use
$\binom n{d-1}/\binom{n}{d}=d/(n-d+1)$.
Thus (12) proves (2) whenever
$x\ge32H_\varepsilon\,2^q$. The remaining range with $k\tau<H_\varepsilon$
down to $x\ge C_\varepsilon q$ is handled in Section 8.
For (1) alone, $q=1$ leaves only $x<64H_\varepsilon$ to handle
by Theorem 8.

### 4.5. A large prescribed defect for repeated permutations

Here $d$ is fixed. We can spend a small error across all slots and
use only logarithmically many padding coordinates. This permits larger
rank defects.

### Lemma 7b (Two halves with possible omissions)

Use a permutation split into two equal halves, one per player, and
any $b$. Draw the tape, reference matrices and affine map independently.
In place of uniform padding, give every slot an independent fair half
flag and draw its padding uniformly in that half. Omit the point if
the specified half has no admissible padding. The resulting joint law of
the tape and table is within $Mk\,2^{-b/2}$ of the reference law.

**Proof.** Condition on the tape, unpadded matrices and placement. In the reference
experiment, exposing the half containing a point before the rest of its
padding gives independent flags with respective parameters $p_A(w)$.
Here $p_A(w)$ denotes the fraction of the padding fiber going to the
first half. Couple each flag to a fair one using a common uniform
number. They disagree with probability $|p_A(w)-1/2|$. When the flags
agree, use identical padding from that fiber. An empty requested fiber
always entails disagreement, as its reference probability is zero.
The conditional probability of any discrepancy is at most the sum
over slots, even if two realized points coincide. Before placement
each payload is independent of $\phi$. The variance estimate in
(8) with $\pi_A=1/2$ bounds its expected contribution by
$2^{-b/2}$. Average the union bound.

**Proof of Corollary 2.**
Choose constants $0<\alpha<1$, $0<\beta<1/2$ with $\alpha\beta>c$.
Take $k=\lfloor\alpha n\rfloor$, $\ell=\lfloor\beta k\rfloor$ and
$b=\lceil(2d+4)\log n\rceil$. Then $a=n-k-b=\Theta_c(n)$,
$M=\Theta_{c,d}(n^{d-1})$, $\ell-\delta=\Omega_c(n)$, and
$Mk2^{-b/2}=O(n^{-2})$. Use the same halves on every pass.

Apply Lemma 7b to the reference law. On the fair flags
simulate (10) with the first $\ell$ slots of each player,
falling back to a public full matrix if necessary.
The probability of too few slots in a specified layer is
$2^{-\Omega_c(k)}$. Indeed, for either count $D$ and any $t>0$,
$\Pr[D\le\beta k]\le(e^{t\beta}(1+e^{-t})/2)^k$ by Markov's
inequality. The base is one at zero with negative derivative there.
Conditional on any flag pattern full layers have the exact matrix law.
By Lemma 7 the error in mean total variation for a defective
layer is at most $2^{-\Omega_c(k)}+2^{1+\delta-\ell}=2^{-\Omega_c(n)}$.
Applying the common padding rule with omissions preserves the bound.
Each player computes points for its own half locally. The stream
guarantee is invoked only on the original reference tables. Thus even
if omissions break the promise the simulated error is at most
$\varepsilon+o(1)$. Theorem 5 applies with cost at most $2p(S+1)$.

For $1\le g\le M$, use $\lfloor M/g\rfloor$ disjoint groups of $g$
layers, filling any unused layers at full rank. Embed the same block
independently in every layer of its group with fresh randomness.
The reference draws independent matrices with exactly the defective
group at nullity $\delta$ per layer on a negative input.
The comparison with fair flags is paid once across all slots.
The remaining errors add over the $g$ exceptional layers and still
total $o(1)$ since $M$ is polynomial in $n$. Lemma 6
gives the asserted nullities and exact immunity. As
$\lfloor M/g\rfloor\ge M/(2g)$, Theorem 5 yields the stated
bound with any $\lambda_{c,d}>0$ small enough that
$\lambda_{c,d}n^{d-1}\le M$ for all sufficiently large $n$.

## 5. Local encodings of disjointness

We return to general $d$ and use the evaluation matrix of Section 2.
Its column space is $\mathrm{RM}(d,n)$. The following encodings keep the addresses
controlled by different input bits disjoint.

### Theorem 8 (Explicit disjointness bound)

Let $1\le d<n/2$ and let $\gamma=1-2\varepsilon>0$ for worst-case error $\varepsilon\in[0,1/2)$. Put $J=\lceil\log(4/\gamma)\rceil$ and define

$$
(t,m)=
 \begin{cases}
 (1,\binom{n-1}{d}) & n\ge 2d+2,\\
 (2,\tfrac12\binom{2d}{d}) & n=2d+1 .
 \end{cases}
$$

Then

$$
4^{tq} t^2 q^2 r(S+1)
 \ \ge\ m\max\left\{\frac{\gamma^3}{500},\
               \frac{\gamma^2}{400(J+1)^2}\right\}.\tag{14}
$$

It suffices to distinguish $\mathrm{AI}(f)>d$ from $\mathrm{AI}(f)=d$ where the degree-$d$ nullities on the zero and one sets are $(1,0)$ for $n\ge2d+2$ and $(1,1)$ for $n=2d+1$. In the latter case both sides of the promise can be restricted to balanced tables.

Sections 6–7 prove this theorem using the
encodings below. The balanced construction of Lemma 10 first
gives the exact nullity for every intersection size. Theorem 11
then increases the count for the two cases used in the lower bound.

For bit vectors $a,b\in\{0,1\}^m$ let $h=\sum_i a_i b_i$ as an ordinary integer. We construct a zero set $U=U(a,b)$. All unspecified points have color one. Each variable bit controls at most two addresses, and the address sets of distinct bits are disjoint.

### Lemma 9

If $n\ge 2d+2$, there is such an encoding with $m=\binom{n-1}{d}$ and
$(\nu(U),\nu(\mathcal{X}\setminus U))=(h,0)$.

**Proof.** Write a point as $(u,z)$ with $u\in\mathbb{F}_2$. The indices are all $d$-sets $T$ in the $n-1$ coordinates of $z$. Below weight $d$ in $z$ both rows are zero-colored, and above it both are one-colored. At $z=T$, the two colors are $a_T$ and $b_T$ in order of increasing $u$.

Write a polynomial vanishing on $U$ as $P_0(z)+uP_1(z)$, with degrees at most $d$ and $d-1$. On the ball of radius $d-1$ both parts vanish, so $P_1=0$ and the only possible terms of $P_0$ have degree exactly $d$. On layer $d$ the value at $T$ is precisely the coefficient of $x_T=\prod_{j\in T}x_j$. It is free exactly when $a_T=b_T=1$. Every such monomial vanishes on $U$. This proves the first nullity. For the other color, all points of total weight at least $d+2$ are available. They contain the complemented radius-$d$ ball because $n-d\ge d+2$.

#### Why the central layer needs a different encoding

At $n=2d+1$, $K(n,d)=N/2$. A table with both ranks full must be balanced. In Lemma 9 the weight can depend on the inputs even when $h=0$. The next construction keeps the weight fixed by exchanging one row in each of two pairs. Basis exchange is familiar in constructions of functions of optimal immunity [22](note/references.bib). Here the two choices must be separately readable by the two parties, and every simultaneous collision must cost one rank.

### 5.1. The balanced construction

### Lemma 10

For $n=2d+1$ there is an encoding on $m=\binom{n-3}{d-1}$ coordinates with $|U|=N/2$ and $(\nu(U),\nu(\mathcal{X}\setminus U))=(h,h)$.

**Proof.** Distinguish coordinates $1,2,3$. For every $(d-1)$-set $T$ of the other coordinates set

$$
P_T=T\cup\{1\},\qquad Q_T=T\cup\{2\},\qquad
 V_T=T\cup\{1,3\},\qquad W_T=T\cup\{1,2\}.
$$

Start with the ball of radius $d$. For each $T$, remove $P_T,Q_T$. Insert $P_T$ if $a_T=1$ and $Q_T$ otherwise. Also insert $V_T$ if $b_T=1$ and $W_T$ otherwise. The four-point groups are disjoint, and each contributes exactly two rows.

Every polynomial of degree at most $d$ vanishing on the unchanged rows has only coefficients $\xi_T,\eta_T$ at $P_T,Q_T$ left. Indeed all lower coefficients vanish first, then every unchanged degree-$d$ row kills its own coefficient. A reserved monomial can contribute on a high row for $T$ only if its ordinary coordinates equal $T$, by cardinality. Evaluation at $V_T$ gives $\xi_T$ and at $W_T$ gives $\xi_T+\eta_T$.

| $a_T$ | $b_T$ | Selected rows | Evaluations forced to zero | Free coefficient |
| --- | --- | --- | --- | --- |
| 0 | 0 | $Q_T,W_T$ | $\eta_T,\ \xi_T+\eta_T$ | none |
| 0 | 1 | $Q_T,V_T$ | $\eta_T,\ \xi_T$ | none |
| 1 | 0 | $P_T,W_T$ | $\xi_T,\ \xi_T+\eta_T$ | none |
| 1 | 1 | $P_T,V_T$ | $\xi_T,\ \xi_T$ | $\eta_T$ |

Thus $\nu(U)=h$. For the other color, let $X^*$ denote the point obtained by flipping every bit of $X$. This bijection preserves the degree filtration in both directions. The image of the complementary color starts from the same radius-$d$ ball, since $n=2d+1$. In each group relabel

$$
(P'_T,Q'_T,V'_T,W'_T)=(W_T^*,V_T^*,Q_T^*,P_T^*).
$$

The unselected high row becomes $P'_T$ if $b_T=1$ and $Q'_T$ otherwise. The unselected low row becomes $V'_T$ if $a_T=1$ and $W'_T$ otherwise. Inclusion reverses under flipping, so $V'_T$ contains only $P'_T$ among all reserved low rows, and $W'_T$ contains precisely $P'_T,Q'_T$. The table therefore applies with $a,b$ exchanged. The free coefficients in the flipped basis are exactly those at $Q'_T$ for the $h$ collisions. This proves $\nu(\mathcal{X}\setminus U)=h$ directly.

#### The promise

When $h=1$ the first kernel is generated by a degree-$d$ monomial. Any one-dimensional vanishing space at degree $d$ has no nonzero element of smaller degree. Otherwise multiplying such an element by a coordinate nonconstant on its support gives a second independent element. The support has at least two points, since a singleton indicator has degree $n$. Both constructions therefore give the promise of Theorem 8 when $h\in\{0,1\}$. In fact every $h>0$ gives immunity exactly $d$, since the free coefficients in each nontrivial kernel are supported on degree $d$ in the indicated basis. In Lemma 9 $m/\binom{n}{d}=(n-d)/n$. In Lemma 10 the ratio is $d(d+1)/(2(2d+1)(2d-1))>1/8$.

### 5.2. The exact capacity of triangular exchanges

The majority-function exchange matrix has been studied by
Li, Kan and Futatsugi [23](note/references.bib). We recall the inversion formula
and optimize the number of triangular groups.
Suppose $n=2d+1$. Let $\mathcal B$ be the radius-$d$ Hamming ball. Its evaluation
matrix is unit triangular, so values on $\mathcal B$ are coordinates. Write $H_{f,e}$
for the coefficient of the value at $e\in\mathcal B$ in the evaluation at $f\notin\mathcal B$.
With $c=d-|e|$ and $s=|f|-d-1$,

$$
H_{f,e}=[e\subseteq f]\binom{c+s}{c}\pmod2
       =[e\subseteq f]\,[c\mathbin{\&}s=0].\tag{15}
$$

Indeed, Boolean-lattice inversion in characteristic two gives the sum of
$\binom{|f|-|e|}{i}$ from $i=0$ to $c$ in the inclusion case. Pascal's identity
gives the first expression. Expanding $(1+t)^{c+s}$ as a product indexed by
the set bits of $c+s$ gives the carry-free criterion.

#### The middle layers

At $|e|=d$, $|f|=d+1$, replacing $f$ by its complement identifies
the matrix with the adjacency matrix of the Kneser graph on $d$-sets
in $[2d+1]$. Its edges join disjoint sets. In a unit lower triangular
submatrix each successive row has a neighbor missed by earlier rows,
namely the corresponding column. Conversely, choosing such a fresh
neighbor for each row gives a unit lower triangular submatrix.
A sequence with this property can be extended until every vertex
is covered, since the graph has no isolated vertices. Thus the
largest size equals the Grundy total domination number, known to
be $\binom{2d}d$ for $d\ge2$ by Brešar, Kos and
Torres [6, Proposition 4.2](note/references.bib). The case $d=1$ is immediate.
An identity submatrix of this size uses all $d$-sets $e$ of $[2d]$
paired with $e\cup\{2d+1\}$. An identity matrix alone lacks the
additional entries required in our two-bit construction.

### Theorem 11

The largest square unit triangular submatrix of $H$, with arbitrary row
and column order, has size $\binom{2d}d$. Consequently the maximum number
of disjoint two-low, two-high groups with block triangular exchange matrix
and nonsingular binary $2\times2$ diagonal blocks is
$m_* = \tfrac12\binom{2d}d$. The optimum is attained with ones along the entire first subdiagonal
of the scalar matrix and, in particular, with diagonal blocks
$\left(\begin{matrix}1&0\\1&1\end{matrix}\right)$.

**Proof.** Take disjoint auxiliary sets $D_i$ of sizes $2^i$ outside the original
coordinates. Let $D(c)$ be the union over the set bits of $c$.
Write $A_e=e\cup D(c)$ and $B_f=([n]\setminus f)\cup D(s)$.
The dummy sets are disjoint from the original coordinates, with
$|D(c)|=c$ and $|D(s)|=s$. Thus $|A_e|=|e|+c=d$ and
$|B_f|=2d+1-|f|+s=d$. For $d=2$ use a singleton $D_0$ and
a disjoint pair $D_1$. If $c=s=1$ both enlarged sets contain
$D_0$. If $c=2$ and $s=1$ the dummy parts are disjoint.
In general (15) says $H_{f,e}=1$ exactly when
$A_e\cap B_f=\varnothing$. Thus the full matrix embeds in a larger
Kneser adjacency matrix, with the same set size $d$ on both sides.
The bound of [6, Proposition 4.2](note/references.bib) still applies for $d\ge2$.
Directly, a triangular submatrix is a skew set-pair
system [29, Corollary 4.4](note/references.bib). To see the bound, assign distinct real
Vandermonde vectors in dimension $2d$ to all elements. Wedge the $d$ vectors
of each set. Pairing the two lists by exterior product gives a triangular
matrix with nonzero diagonal in top degree. Its rank is at most
$\dim\bigwedge^d\mathbb{R}^{2d}=\binom{2d}d$.
An invertible binary two-by-two block can be permuted to unit triangular
form since it contains a zero and a perfect matching. This proves both upper bounds.
The auxiliary sets are shared between the two lists. Their function is
to record binary carries as actual intersections without increasing the
size of either set beyond $d$.

For attainment, for every $0\le j<u$ construct $\binom{u-1}j$ pairs
$(e_i,f_i)$ of $j$-sets and $(j+1)$-sets on $[u]$ whose inclusion matrix
(rows $f$, columns $e$) is lower triangular with ones on the diagonal
*and the first subdiagonal*. The endpoints $j=0,u-1$ need one pair.
Otherwise concatenate the lists for $(u-1,j)$ and $(u-1,j-1)$, adjoining
$u$ to both sets in each pair of the second list. First permute the old
coordinates of that list so that its first high set equals the last low
set of the first list. Both have size $j$. This supplies the joining
subdiagonal one. The upper right block is zero because its low sets contain
$u$. Pascal's identity gives the size. Apply this at $(2d+1,d)$ and group
consecutive pairs. The length is even since $\binom{2d}d=2\binom{2d-1}{d-1}$.

#### The two promised ranks

Write the low sets in each group as $P_i,Q_i$ and the high sets as
$V_i,W_i$ in the order of Theorem 11. Start from the ball and keep
$P_i$ for $a_i=1$ or $Q_i$ for $a_i=0$. Add $V_i$ for $b_i=1$ or $W_i$ for
$b_i=0$. All other ball rows stay in place. The resulting class $U$ has
size $K=N/2$. In ball coordinates the residual square system consists of
the chosen high rows against the omitted low columns. Its diagonal is
$1-a_i b_i$. When there is no intersection the system is invertible.
With exactly one intersection it is singular, and deleting that row and
column gives a unit triangular minor of size $m_*-1$. Hence $\nu(U)=1$.

For completeness, the degree-$d$ code is self-dual in length $2^{2d+1}$.
Products of two monomials have degree at most $2d$, hence their sums over
the cube vanish in $\mathbb{F}_2$. Dimension $N/2$ gives equality with the dual.
The orthogonal complement of the restriction to $U$ consists of restrictions
of codewords supported in $U$, so $|U|-\operatorname{rank} E_U=\nu(U^c)$. Therefore the
two nullities agree. A one-dimensional kernel cannot contain a nonzero
polynomial of smaller degree. Its support has at least two points since a
singleton indicator has degree $n$. Multiplication by a coordinate separating
two support points would give a second independent polynomial in the kernel.

This supplies the central $m$ in Theorem 8. The count improves
on Lemma 10 by a factor $2-1/d$. For example, $n=11$ gives
126 groups in place of 70. Theorem 8 uses only
$h\in\{0,1\}$. Lemma 10 retains the stronger identity $(h,h)$
for every $h$.

To see the distinction, at $d=2$ one valid chain, writing $12$ for
$\{1,2\}$ and so on, is

$$
(12,123),\ (14,124),\ (34,134),\ (35,345),\ (15,135),\ (25,125).
$$

For three intersections, the selected high rows are $123,134,135$
and the omitted low columns are $14,35,25$. The residual matrix is
$\left(\begin{matrix}0&0&0\\1&0&0\\0&1&0\end{matrix}\right)$.
It has nullity one. Thus the triangular construction need not have
nullity equal to the intersection size.

## 6. A communication estimate

We now prove Theorem 8. We need a distribution fixed independently of the read order. A worst-case disjointness lower bound [26](note/references.bib) applied after fixing the order would allow the input to depend on it. The next estimate is a version of the information and cut-and-paste argument of Bar-Yossef et al. [2, Lemma 6.3](note/references.bib). We give details to track the average over coordinates.

Reuse the symbols $\mu_i$ here and in Section 8 for bit distributions. Under $\mu_0$ all pairs $(a_i,b_i)$ are independent. All $D_i,Z_i$ are mutually independent fair bits. Selector $D_i$ chooses which party gets $Z_i$, with the other bit zero. Under $\mu_i$, pair $i$ is replaced by $(1,1)$, and all other pairs retain their independent laws. Write $\Delta_i$ for the absolute difference of acceptance probabilities under $\mu_i$ and $\mu_0$.

### Lemma 12

For any deterministic two-party protocol with transcript length at most $C$ bits, including the output bit, $\sum_{i=1}^m\Delta_i^2\le 25\ln(2)C\le25C$. The same bound holds with independent public randomness.

**Proof.** Use $\mathcal{H}(P,Q)^2=1-\sum_t\sqrt{P(t)Q(t)}$ for Hellinger distance. It is Euclidean distance between square roots divided by $\sqrt2$. Cauchy–Schwarz gives $\mathrm{TV}\le\sqrt2 \mathcal{H}$. For equiprobable laws $P,Q$ of a transcript conditioned on a fair bit $Z$, let $\bar P=(P+Q)/2$. Jensen's inequality for $-\ln$ yields
$D_{\mathrm{KL}}^{\mathrm{nat}}(P\Vert \bar P)\ge-2\ln\sum_t\sqrt{P(t)\bar P(t)}\ge2\mathcal{H}^2(P,\bar P)$.
The triangle inequality via $\bar P$ now gives $\mathcal{H}^2(P,Q)\le 2\ln(2) I(Z;\text{transcript})$, with information in bits.

Fix $i$ and $D_{-i}$. Let $P_{uv}$ be the transcript law with pair $i$ fixed to $(u,v)$. The remaining inputs of the two parties are independent under this conditioning. Each transcript has a rectangular preimage, since each successive message restricts just one side for a fixed history. Hence pointwise $P_{00}P_{11}=P_{01}P_{10}$. Writing $\alpha=\mathcal{H}(P_{00},P_{10})$ and $\beta=\mathcal{H}(P_{00},P_{01})$ gives

$$
\mathcal{H}(P_{00},P_{11})=\mathcal{H}(P_{01},P_{10})\le\alpha+\beta.
$$

Under $\mu_0$ the conditional law is $\bar P_0=P_{00}/2+(P_{10}+P_{01})/4$. Inserting $P_{00}$ between this mixture and $P_{11}$ gives

$$
\mathrm{TV}(\bar P_0,P_{11})\le \tfrac14\sqrt2(\alpha+\beta)+\sqrt2(\alpha+\beta)
 =\tfrac{5\sqrt2}4(\alpha+\beta).
$$

Averaging over $D_{-i}$ and squaring gives $\Delta_i^2\le(25/4)\mathbb{E}(\alpha^2+\beta^2)$. The fair-bit inequality for the two choices of $D_i$ gives $\mathbb{E}(\alpha^2+\beta^2)\le4\ln(2) I(Z_i;\Pi\mid D)$ for transcript $\Pi$ under $\mu_0$.

The $Z_i$ are independent given $D$. Thus $\sum_i I(Z_i;\Pi\mid D)\le I(Z;\Pi\mid D)\le C$ by conditional subadditivity and padding to fixed length. For public randomness condition on the coins and use Jensen's inequality.

## 7. One random coloring

For each address group $i$, the encoding uses at most $t$ Alice addresses and $t$ Bob addresses. Place the entire table by a uniform invertible affine map $\phi$, independently of the algorithm's random tape $\rho$, which includes its schedule. For fixed $\phi,\rho$ let $\delta_i$ be the absolute gap in acceptance probabilities under the two input laws $\mu_0,\mu_i$. Only the input pairs are random in this definition. The promise and worst-case guarantee give

$$
\gamma m\le \mathbb{E}_{\phi,\rho}\sum_i\delta_i.\tag{16}
$$

Indeed, for each fixed placement the $\mu_0$ minus $\mu_i$ acceptance gap, averaged over the tape, is at least $\gamma$ for each $i$. Taking absolute values before averaging can only increase the bound.

### 7.1. Conflicting addresses

Divide the base word of length $\ell_{\mathrm{w}}\le qN$ into $L\ge1$ consecutive chunks whose sizes differ by at most one, allowing empty chunks. Call $i$ bad if a chunk contains both an Alice and a Bob address of $i$. Write $b_L$ for the number of bad indices and put $F=t^2q^2$. Then

$$
\mathbb{E} b_L\le 2Fm/L.\tag{17}
$$

Fix the tape and a cross-party address pair. Its images are uniform distinct points by double transitivity. Given the first image, at most $q$ chunks contain it. For $\ell_{\mathrm{w}}>0$ these chunks contain at most $q(\lceil \ell_{\mathrm{w}}/L\rceil-1)$ other distinct points in total. Thus the collision probability is at most $q\ell_{\mathrm{w}}/(L(N-1))\le 2q^2/L$. For $\ell_{\mathrm{w}}=0$ there are no collisions. Sum over at most $t^2$ pairs per index.

### 7.2. Averaging the communication cost

Fix $\phi,\rho$ and any set $G$ of good indices chosen without the input. Assign each chunk independently and fairly to Alice or Bob. Retain $i\in G$ if every chunk touching its addresses has the corresponding owner. At most $2tq$ chunks impose conditions and none conflict. The probability of retention is at least $4^{-tq}$. Reuse the coloring on all $r$ repetitions.

For any fixed coloring with retained set $H$, sample every pair outside $H$ publicly and independently from its $\mu_0$ marginal. Each player can process every chunk assigned to that player using the public values and their own inputs on $H$. At chunk boundaries the players pass the state. With the output this costs at most $(rL-1)S+1\le rL(S+1)$ bits. For $i\in H$ the outside sample has exactly its joint law under both hypotheses, independently of the retained pairs. Thus each simulated gap is exactly $\delta_i$.

Lemma 12 gives $\sum_{i\in H}\delta_i^2\le25rL(S+1)$ for every coloring. Average this inequality over the coloring. The weights $\delta_i^2$ are fixed before drawing it. Linearity of expectation gives, with $W=4^{tq}r(S+1)$,

$$
4^{-tq}\sum_{i\in G}\delta_i^2
 \le \mathbb{E}_H\sum_{i\in H}\delta_i^2\le25rL(S+1),
 \qquad \sum_{i\in G}\delta_i^2\le25WL .\tag{18}
$$

### 7.3. From one scale to several

The point of (18) is that each index contributes its squared gap in proportion to its probability of retention. This lets us use a single random coloring even when no one coloring covers all good indices.

A set $G$ of good indices may depend on the placement and tape, as long as it is chosen before the input and the coloring. Cauchy–Schwarz on $G$ followed by concavity of the square root gives

$$
\mathbb{E}_{\phi,\rho}\sum_{i\in G}\delta_i
 \le \mathbb{E}_{\phi,\rho}\sqrt{25WL|G|}
 \le \sqrt{25WL\,\mathbb{E}_{\phi,\rho}|G|}.\tag{19}
$$

#### One scale and an explicit constant

Take $L=\lceil4F/\gamma\rceil$ and all good indices as $G$. Each discarded index costs at most one in (16), so (17) bounds the expected loss by $\gamma m/2$. With $L\le5F/\gamma$,

$$
\frac{\gamma m}{2}\le\sqrt{25WLm}\le\sqrt{125WFm/\gamma}.
$$

Squaring proves $WF\ge\gamma^3 m/500$. In particular, for error $1/3$ and a repeated permutation, $p(S+1)\ge m/864000$ in the balanced case and $p(S+1)\ge m/54000$ in the other case. These are explicit lower bounds with no attempt to optimize the constants.

#### Several scales for small advantage

Use $L_j=F2^j$ chunks at level $j=0,\dots,J$. For each placement and tape, put an index in $G_j$ at the first level where it is good. Indices good at no level are bad at level $J$, so the expected loss from omitting them is at most $2m/2^J\le\gamma m/2$.

Clearly $\mathbb{E}|G_0|\le m$. For $j\ge1$, membership in $G_j$ implies a conflict at level $j-1$. By (17),

$$
\mathbb{E} |G_j|\le \mathbb{E} b_{L_{j-1}}\le 4m\,2^{-j}.
$$

In particular $L_j \mathbb{E} |G_j|\le4Fm$ at every level. This reasoning does not require nested partitions. Apply (19) separately at each level. The groups are disjoint, so (16) gives

$$
\frac{\gamma m}{2}\le \sum_{j=0}^J \mathbb{E}\sum_{i\in G_j}\delta_i
 \le (J+1)\sqrt{100WFm}.
$$

It follows that $WF\ge\gamma^2m/(400(J+1)^2)$. Together the two estimates prove Theorem 8.

### Corollary 13 (Transfer by symmetry)

Consider a promise problem on labelings of $N\ge2$ positions invariant
under a doubly transitive permutation group. For $a,b\in\{0,1\}^m$, suppose there
are $2m$ pairwise disjoint address sets of size at most $t$, one
per bit, independent of the input. The labels in each set depend
only on its bit and all labels outside the sets are fixed.
Require that all encodings with $\sum_i a_i b_i=0$ are promised
inputs of one answer and all encodings with $\sum_i a_i b_i=1$
are promised inputs of the opposite answer. Then (14) holds with these $t,m$.

**Proof.** Place the encoding by a uniform group element. Double transitivity gives
the same cross-pair collision probability, and invariance gives the same
average gap. The protocol and the two scale estimates use only these
properties and the ownership of the input bits. In particular, the result
applies to testing whether both parts of a code partition determine every
codeword whenever the code has the stated symmetry and encoding.

## 8. When only two rows are needed

This section proves (2) in the remaining range

$$
k\tau < H_\varepsilon,\qquad k\ge2q+\lceil\log(256/\gamma)\rceil .
$$

A layer may rarely have private rows on both sides. Directly conditioning
the stream guarantee on seeing such a pair could select favorable
algorithm tapes. Instead we use the signed acceptance gap and average
over the tapes. Two weights have different roles. One cancels the
probability of choosing a particular pair among eligible pairs. The
other cancels the thinning used to keep each player's expected count
bounded.

Use the partition of Section 4.2 with
$L=\lceil16q^2/\gamma\rceil$. Here the coloring, including the
auxiliary coins, is random and is averaged over. We do not choose
a favorable coloring as in Section 4.4. Define

$$
W=(1+k\pi_A)(1+k\pi_B).
$$

In regular layers take independent flags with
$\rho_c=\pi_c/(2(1+k\pi_c))$ for $c=A,B$, and use zero rates in
irregular layers. These choices obey $\rho_c\le\min_w p_c(w)$.
On regular layers,

$$
W\rho_A\rho_B=\pi_A\pi_B/4,\qquad k\rho_c\le1/2.\tag{20}
$$

In layer $T$ let $a_T,b_T$ be the two exclusive flag counts, and put
$N_T=a_T b_T$. Keep every layer with $N_T>0$, writing $\mathcal H$
for these layers. Independently in each kept layer choose one of its
$N_T$ ordered Alice–Bob pairs uniformly. All other rows are public,
including any other rows with exclusive flags. We have

$$
\mathbb{E} W\le(1+k\tau)^2,\qquad
 \mathbb{E}\left[W\sum_T(N_T)^2\right]\le
      \tfrac{9}{16} M k(k-1)\tau^2 .\tag{21}
$$

For the first inequality expand $W$ and apply (6).
For the second, conditional on the tape, coloring and placement, the
multinomial flag counts satisfy

$$
\mathbb{E}[(N_T)^2\mid\text{tape, coloring, placement}]
 =k(k-1)\rho_A\rho_B
 \big[1+(k-2)(\rho_A+\rho_B)+(k-2)(k-3)\rho_A\rho_B\big].
$$

Indeed two ordered pairs can agree in both positions, in one, or in
neither. Crossed positions cannot share a slot. The bracket is at most
$(1+k\rho_A)(1+k\rho_B)\le9/4$. Multiply by $W$ and apply
(20) and (6). Irregular layers contribute zero.

### 8.1. Two private rows

Give each kept layer one disjointness coordinate $(u,v)$.
Order the two selected rows last, Alice's first among the two.
Use $k-2$ public identity rows on the first $k-2$ columns with zeros
at the end. The two remaining rows have independent uniform public
prefixes of length $k-2$. In the last two columns Alice chooses
$(1,0)$ or $(1,1)$ according as $u=0$ or $1$, and Bob chooses
$(0,1)$ or $(1,1)$ according as $v=0$ or $1$. Multiply on the
right by a fresh public uniform invertible matrix and restore slot order.

For any disjoint pair the result is uniform full rank. For $(1,1)$
it is uniform of nullity one conditioned on the unique nonzero left
relation having a one in both specified positions. The other entries
of the relation are the sum of the random prefixes. Use transitivity
of the right action as in Lemma 7. Layers outside $\mathcal H$
are generated publicly at full rank. Use the flag-dependent padding
rule everywhere.

Condition on the tape, placement, coloring, flags and selected pairs.
Let $g_T$ for $T\in\mathcal H$ be the signed acceptance gap (full minus
defective) under the two bit laws of Lemma 12, averaging over
the remaining public random choices. Set $g_T=0$ off $\mathcal H$.
The conditional protocol costs at most $C=rL(S+1)$. Lemma 12
gives $\sum_T g_T^2\le25C$. Cauchy–Schwarz first over layers and then
over the public experiment gives

$$
\mathbb{E}\left[W\sum_T N_Tg_T\right]
 \le\sqrt{25C\,\mathbb{E} W\,\mathbb{E}\left[W\sum_T(N_T)^2\right]} .\tag{22}
$$

### 8.2. A lower bound on the weighted gap

Fix $T$ and distinct slots $i,j$. Let $F_{ij}$ be the event that this
ordered pair is selected in $T$. We show

$$
\mathbb{E}[W N_T \mathbf{1}_{F_{ij}} g_T]\ge\gamma\tau^2/8 .\tag{23}
$$

For $\sigma=0,1$ consider a reference input independent of both the
algorithm tape and the coloring. At zero use full matrices everywhere.
At one use the specified defective law for $T,i,j$ above and full
matrices elsewhere. Use independent uniform padding and a uniform
affine placement. Let $Z_\sigma$ be the stream's acceptance bit.
Then $\mathbb{E} Z_0-\mathbb{E} Z_1\ge\gamma$. The bit $Z_\sigma$ uses the tape but is
independent of the coloring conditional on the tape and reference
input. Let $J_\sigma$ indicate that the actual placed addresses of
$i,j$ have classes $A,B$ respectively.

Write $a_\sigma$ for the corresponding conditional acceptance
probability in the simulation on $F_{ij}$, so $g_T=a_0-a_1$ there.
Conditional on the flags, the expectation over the choice of pair
of $N_T\mathbf{1}_{F_{ij}}$ is exactly the indicator of flags $A,B$
in slots $i,j$. Thus after this cancellation no conditions remain on
any other flags. In computing the weighted acceptance we may force
the choice of $i,j$ when eligible and average all other flags as
originally drawn. With this pair fixed the unpadded matrix law in
$T$ is exactly the indicated law for each sign. All other layers
are full under both hypotheses, with the same matrix law for every
choice of pairs. Hence all other padding averages to independent
uniform strings by (7).

For clarity, condition on the tape, coloring and placement, and
integrate over unpadded matrices drawn from the corresponding reference
law. For fixed matrices write $w_i,w_j$ for the payloads at issue.
Let $z_\sigma$ be the mean acceptance with these two paddings uniform
in their prescribed classes and the others independent uniform.
Use zero when a prescribed class is empty. With expectations over
the common variables, the preceding argument and (20) give

$$
\begin{aligned}
 \mathbb{E}[WN_T\mathbf{1}_{F_{ij}}a_\sigma]
   &=\tfrac14\mathbb{E}[\mathbf{1}_{\mathrm{regular}}\pi_A\pi_B z_\sigma],\\
 \tfrac14\mathbb{E}[J_\sigma Z_\sigma]
   &=\tfrac14\mathbb{E}[p_A(w_i)p_B(w_j)z_\sigma].
 \end{aligned}
$$

The same $z_\sigma$ occurs in both lines. The two reference paddings
are independent even for equal payloads. Consequently

$$
\left|\mathbb{E}[WN_T\mathbf{1}_{F_{ij}}a_\sigma]
 -\tfrac14\mathbb{E}[J_\sigma Z_\sigma]\right|\le\tfrac{6}{4}\,2^{-k}.\tag{24}
$$

Indeed the absolute difference of the two weights before the factor
$1/4$ has mean over $\phi$ at most

$$
\pi_A\pi_B\Pr[\text{irregular}]
 +\mathbb{E}|p_A(w_i)-\pi_A|+\mathbb{E}|p_B(w_j)-\pi_B|
 \le 4\cdot2^{-k}+2\cdot2^{-b/2}.
$$

Here (8) applies because the unpadded rows are independent
of $\phi$ under the reference law. Use $\pi_A+\pi_B\le1$ and $b=2k$.

The two reference points coincide with probability at most $2^{-b}$.
Otherwise their placed addresses have a common chunk with probability
at most $2q^2/L$. For fixed reference points, placement and tape,
averaging the coloring gives probability $\tau^2$ for opposite
specified classes if there is no conflict and zero otherwise. Hence

$$
0\le\tau^2\mathbb{E} Z_\sigma-\mathbb{E}[J_\sigma Z_\sigma]
 \le\tau^2(2^{-b}+2q^2/L).
$$

By subtraction, the left side of (23) divided by $\tau^2/4$
is at least

$$
\gamma-12\cdot2^{-k}/\tau^2-2^{-b}-2q^2/L
 \ge\gamma(1-45/256)>\gamma/2 .
$$

The three losses in units of $\gamma/256$ are at most $12$, $1$ and
$32$. Only the full sign needs the lower estimate on the colored gap.
This proves (23). Sum it over the $Mk(k-1)$ ordered choices.
Exactly one pair is selected per kept layer. Combining (22)
and (21) yields

$$
rL(S+1)=\Omega\left(\frac{\gamma^2 Mk^2\tau^2}{(1+k\tau)^2}\right).
$$

Since $k\tau<H_\varepsilon=8192(J+1)$ and $L=O(q^2/\gamma)$, this is the
required sparse estimate.

### 8.3. Completion of Theorem 1

Put $C_\varepsilon=32(2+\lceil\log(256/\gamma)\rceil)$.
If $x\ge C_\varepsilon q$, then $k=\lfloor x/16\rfloor\ge 2q+\lceil\log(256/\gamma)\rceil$. Either (12) applies or
the two-row argument applies. Since $Mk^2=\Omega(xB_d)$ by
(13), both give

$$
4^q q^2 r(S+1)=\Omega\left(\frac{\gamma^3}{(J+1)^2}xB_d\right),
$$

establishing (2). If $x<C_\varepsilon q$ and $n\ge2d+2$,
(14) with $t=1$ gives
$4^q q^2 r(S+1)=\Omega(\gamma^2 B_d/(J+1)^2)$.
Now $xB_d\le C_\varepsilon q B_d$ and $C_\varepsilon=O(J+1)$. Multiplying
by $q$ suffices for (3) with the same factor
$\gamma^3/(J+1)^2$, since $\gamma(J+1)\le4$.
For $n=2d+1$ use (14) with $t=2$ and
$m/B_d=(d+1)/(2(2d+1))\ge1/4$ for (4).

For (1) take $q=1,r=p$. If $x\ge64H_\varepsilon$,
(12) directly gives $p(S+1)=\Omega(\gamma^2 x B_d)$.
Otherwise Theorem 8 yields
$p(S+1)=\Omega(\gamma^2 B_d/(J+1)^2)$ and
$x<64H_\varepsilon=O(J+1)$. This proves the stated uniform version of
(1) without the two-row argument. At fixed positive $d$ and
fixed error the one-pass lower bound tends to infinity, so the additive
one does not affect the matching order of space.

## 9. Information sets in two families of codes

A set of coordinates of a linear code is an *information set* if
its size is the dimension of the code and the corresponding rows of
the transposed generator matrix are independent. We consider the same
stream model on a known set of coordinates. A label specifies membership
in a set $U$. Our examples will always have $|U|$ equal to the dimension
and $U^c$ spanning, so the lower bounds also apply to testing $U$ alone.

The preceding transfer has two distinct requirements. An algebraic
construction prescribes the answer regardless of the padding. A random
placement makes the ownership fractions concentrate within each set of
paddings for a fixed row. For Grassmann codes two subspaces can intersect
in different dimensions, so the placement need not be doubly transitive.

### 9.1. A sufficient condition for transferring rank

Fix a prime power $Q$ and a finite set $\mathcal P$ of $N'\ge 8$
addresses. Let a random permutation $\phi$ of $\mathcal P$ preserve the
problem and promise. Suppose one can encode $M$ matrices of order $k$
over $\mathbb F_Q$. For each layer $T$, slot $i$ and row value
$w\in\mathbb F_Q^k$ there is an address $x(T,i,w,v)$ depending on an
extra parameter $v$ uniform on a finite nonempty set. The encoded set
consists of fixed public addresses and one such address per row. It may
be permuted by $\phi$. For a fixed subset $A\subseteq\mathcal P$ of
density $\pi$, write

$$
P_\phi(T,i,w;A)=\Pr_v[\phi(x(T,i,w,v))\in A].
$$

### Lemma 14 (Transfer by concentration on each fiber)

Suppose that for every $T,i,w,A$ one has

$$
\mathbb{E}_\phi P_\phi=\pi,\qquad
 \mathrm{Var}_\phi P_\phi\le4\pi Q^{-2k}.
$$

Use $J,\gamma,H_\varepsilon$ as in Section 2 and
$\tau=2^{-q}$. Assume $k\tau\ge H_\varepsilon$ and
$1\le\delta\le\lfloor k\tau/64\rfloor$. Suppose that for every choice
of the extra parameters the encoding gives opposite promised answers
when all matrices are invertible and when exactly one has nullity
$\delta$ and the others are invertible. For a word of multiplicity
$q$ repeated $r$ times, worst-case error at most $\varepsilon$ requires

$$
4^q q^2 r(S+1)=\Omega(\gamma^2 M k^2\log Q).
$$

The constant is absolute.

**Proof.** Use $16q^2$ chunks and the coloring of Section 4.2. Its proof
uses only the size of the address set, so both exclusive classes
can be given densities $\pi_c\ge\tau/8$ before placing the encoding.
A layer is regular if every slot and every payload has proportion
at least $\pi_c/2$ in each class $c$. The variance bound, Chebyshev
and a union bound over $kQ^k$ choices give failure probability at most

$$
16 k Q^{-k}(1/\pi_A+1/\pi_B)\le256 k Q^{-k}/\tau .
$$

Use the same flag probabilities as in Section 4.4 and the
mixture in (7), now using the uniform mass of $v$ in
the slot and its own proportions. This still recovers the uniform law
exactly. Private points are processed only by their owner.

Set $\ell=\lfloor k\tau/32\rfloor$. In (10) replace the
last block $G_B B$ by $-G_B B$ and draw all matrices over $\mathbb F_Q$.
The right kernel is $(0,-Ay,y)$ with $(A+B)y=0$.
The left relations for $u(A+B)=0$ are

$$
(-uG_A^{-1}C+uG_B^{-1}E_0,\ uG_A^{-1},\ -uG_B^{-1}).
$$

The two uniform injections and the uniform linear map in
Lemma 7 have the same justification over this field. The
probability that a uniform $\delta$-space projects noninjectively on
a specified block is at most the expected number of nonzero vectors
in the kernel of that projection, at most
$(Q^\delta-1)(Q^{k-\ell}-1)/(Q^k-1)\le Q^{\delta-\ell}$.
As in Lemma 7a, the full layers have exactly the
reference law, even if some lack enough flags. The additional error
at the one specified defective layer is at most

$$
256k Q^{-k}/\tau+2\exp(-k\tau/128)+2Q^{\delta-\ell}.
$$

Each term is at most $\gamma/16$ since $1/\tau\le k$,
$k^2\le 2^{k/2}$ in this range, $\delta\le\ell/2$ and
$\ell\ge256(J+1)$. Apply Theorem 5 to $M$ pairs of order
$\ell$ with ranks $\ell$ and $\ell-\delta$, at advantage at least
$\gamma/2$. The simulation costs at most $16q^2 r(S+1)$ bits.

### 9.2. Affine polynomial evaluations and exterior powers

For generalized Reed–Muller codes take all evaluations on
$\mathbb F_Q^n$ of polynomials of total degree at most $d$ with
individual degrees below $Q$ [21](note/references.bib). Let $K_Q$ be the number
of such monomials. For Grassmann codes [16](note/references.bib) the coordinates
are the $d$-dimensional subspaces of $\mathbb F_Q^n$. The row at a
subspace is the exterior product of an ordered basis, in the standard
basis of $\bigwedge^d\mathbb F_Q^n$. Changing this basis of the
subspace only rescales its row. The dimension is
$B_d=\binom{n}{d}$ since coordinate subspaces give all standard rows.

### Theorem 15 (Testing an information set)

Let $d\ge1$, $k=\lfloor n/(16d)\rfloor$ and $k\ge 2H_\varepsilon$.
Consider either family, requiring also $k\ge d$ for Grassmann codes.
Write $D=K_Q$ or $D=B_d$ for its dimension. For every prescribed
$1\le\delta\le\lfloor n/(2048d)\rfloor$, even with $|U|=D$ and $U^c$
spanning, distinguishing rank $D$ from $D-\delta$ on $U$ in $p$
passes over a repeated input-independent permutation requires

$$
p(S+1)=\Omega\big(\gamma^2(n/d)D\log Q\big).
$$

For fixed $d$ and fixed error, the one-pass space is
$\Theta_{d,\varepsilon}(n^{d+1}\log Q)$ bits, uniformly in the field size
as $n$ tends to infinity. The upper bound is deterministic and takes
polynomially many field operations in $n,D$ per label.

**Proof.** Split the $n$ coordinates into four groups of dimensions

$$
a=n-5k-1,\quad k,\quad k+1,\quad b=3k
$$

called the first, data, marker and padding groups, respectively.
Since $n\ge16dk$ and $k\ge1$, we have $a\ge 2d+1$.
Write $s_0,\ldots,s_k$ for the marker basis and $u_1,\ldots,u_k$ for
the data basis. Let the row in slot $i$ have payload $w$. The marker
$s_0+s_i$ distinguishes the slot even if some payloads are equal
or zero. In both constructions a full layer contributes a basis of
a $k$-dimensional space after the fixed rows have been factored out.

#### Affine evaluations

Order the field as $\xi_0=0,\xi_1=1,\ldots,\xi_{Q-1}$.
For a multi-index $\alpha$ with entries below $Q$, write
$|\alpha|=\sum_j\alpha_j$ and $\xi_\alpha=(\xi_{\alpha_j})_j$.
Use the Newton polynomials

$$
L_\alpha(y)=\prod_j\prod_{h<\alpha_j}(y_j-\xi_h).
$$

They preserve the degree filtration by triangular change of basis from
monomials. At $\xi_\beta$ the value is zero unless $\alpha\le\beta$
coordinatewise, and it is nonzero at $\xi_\alpha$. In particular the
nodes of total index at most $t$ determine all reduced polynomials of
degree at most $t$ in their variables.

For each first-group index $\beta$ with $|\beta|\le d$ fix
$y=\xi_\beta$. In the remaining coordinates take all nodes of total
index at most $d-|\beta|$, with one modification when $|\beta|=d-1$.
In each such layer $T=\beta$, replace the $k$ data unit points by

$$
(w,s_0+s_i,v),\qquad i=1,\ldots,k,
 \qquad v\in\mathbb F_Q^b .
$$

Here each $v$ is a free padding choice for its slot. All resulting
points are distinct, giving exactly $K_Q$ points. To compute nullity
expand the polynomial as $\sum_\alpha L_\alpha(y)P_\alpha$, where
the remaining degree is at most $d-|\alpha|$. In increasing index
sum, the complete layers below $d-1$ force all their coefficients
$P_\alpha$ to vanish. At an active layer only its own affine
coefficient survives, multiplied by a nonzero scalar. Its constant,
marker and padding terms vanish by the fixed points. The other
equations are precisely the rows of the layer matrix on its $k$
data coefficients. At index sum $d$ the remaining coordinates are
zero, so all data terms vanish and the last constants are forced to
zero. These conditions are sufficient as well. The nullity is the
sum of the layer nullities.

Reverse the list of field elements in each first-group coordinate
and take the unmodified nodes of total index at most $d$ in this
new ordering. Their old first-group index sum is at least
$a(Q-1)-d>d$, so they witness full rank of the complement.
A uniform affine permutation preserves ranks, since substitution
and reduction by $x_j^Q=x_j$ do not increase degree and the inverse
has the same property. Double transitivity gives variance at most
$\pi Q^{-b}$ for a fiber of $Q^b$ distinct points.

#### Grassmann evaluations

Use one layer per $(d-1)$-subset $T$ of the first group.
Include all coordinate $d$-spaces except the $Mk$ spaces spanned by
a $T$ and one data basis vector $u_j$. For an ordered $T$ with
basis $e_{t_1},\ldots,e_{t_{d-1}}$, include in slot $i$ the span of

$$
e_{t_1}+v_1,\ \ldots,\ e_{t_{d-1}}+v_{d-1},\
 s_0+s_i+w+v_d ,
$$

where $v_1,\ldots,v_d$ are arbitrary padding vectors. Projection
away from the padding group recovers $T$, $i$ and $w$, since the
last vector is normalized at $s_0$. The two marker entries ensure
the space is not a coordinate space. Thus $|U|=B_d$.
Modulo the included coordinate wedges, only the terms
$e_{t_1}\wedge\cdots\wedge e_{t_{d-1}}\wedge u_j$ survive, with
coefficients $w_j$ in coordinate order. Each layer contributes
exactly its matrix nullity, independently of the padding.

Every nonzero linear functional on the exterior power is nonzero on
a coordinate wedge. Keep its first $d-1$ factors and add arbitrary
combinations of the $n-d$ outside basis vectors to the last factor.
These $Q^{n-d}$ subspaces are distinct, and the functional is a
nonzero affine function of the coefficients. At least
$(1-1/Q)Q^{n-d}>B_d$ of the subspaces have nonzero value. Indeed
$\binom{n}{d}\le(en/d)^d\le 2^{n/2}$ for $n/d\ge16$, and $n-d-1>n/2$
here. The complement of $U$ therefore spans.

#### Concentration without double transitivity

A uniform element of $\mathrm{GL}_n(\mathbb F_Q)$ preserves ranks by the
induced invertible exterior power. It acts transitively on $d$-spaces
and on ordered pairs with zero intersection by extension of bases.
Two independent uniform paddings in one fiber describe two graphs of
linear maps from a common $d$-space into the padding group. They
intersect nontrivially only if the difference map kills some nonzero
vector. This has probability at most $(Q^d-1)Q^{-b}\le Q^{-2k}$.

Two independent uniform $d$-spaces in the entire ground set intersect
nontrivially with probability $\eta\le (Q^d-1)^2/(Q^n-1)\le 2Q^{-2k}$, by counting common nonzero vectors. Given zero intersection,
the placed pair has the law of the uniform pair with the same condition.
Given a nontrivial intersection the first placed space is still uniform.
For any fixed class of density $\pi$ this gives

$$
\mathbb{E}_\phi P_\phi^2\le\frac{\pi^2}{1-\eta}+\pi Q^{-2k}.
$$

Since $\eta/(1-\eta)\le 3Q^{-2k}$ here, Lemma 14 applies.
Varying just the last vector would leave a common $(d-1)$-space and
would not justify this estimate for $d>1$.

#### Counting layers

Let $A_j(n)$ count indices of sum $j$ with entries below $Q$ in
the affine case, or $j$-subsets in the Grassmann case. In both cases

$$
\frac{n-j+1}{j} A_{j-1}(n)\le A_j(n)
 \le\frac{n+j-1}{j} A_{j-1}(n)\quad(1\le j\le d).
$$

For the lower bound increment a zero coordinate and count at most
$j$ possible predecessors. For the upper bound weight an increment
of coordinate $i$ by its new value. Each result receives weight
$j$, and each predecessor sends at most $n+j-1$. Thus $D\le 2A_d(n)$.
A uniform index of sum $d-1$ has at most $d-1$ nonzero coordinates,
so by symmetry

$$
M=A_{d-1}(a)\ge
 \left(1-\frac{(5k+1)(d-1)}{n}\right)A_{d-1}(n)
 \ge \frac12 A_{d-1}(n).
$$

Since $k\ge n/(32d)$, we have $Mk^2=\Omega((n/d)D)$.
Use Lemma 14 at $q=1$, $r=p$. Its defect limit is
$\lfloor k/128\rfloor=\lfloor n/(2048d)\rfloor$.
For fixed $d$ both dimensions are $\Theta_d(n^d)$ uniformly in $Q$.
An address can be stored as $n$ field elements or a basis of $d$
vectors of length $n$. Store independent addresses and pivot columns
as in Section 2.1 in $O(d n D\log Q)$ bits. Over any field
use $\det(I-tH)$ in (5), replacing $1+ta+t^2\sum$
by $1-ta-t^2\sum$. The same Schur complement proof applies, and
the last coefficient gives the determinant up to sign. This takes
$O(D)$ temporary field elements and $O(D^5)$ operations and entry
queries per label. A queried entry is a monomial or a $d$-rowed
minor, computable in polynomial time with $O(n+d^2)$ additional
field elements. This fits the stated space bound.

## 10. Related work and open questions

#### Evaluation codes

Carlet [7, Chapter 9](note/references.bib) develops the algebraic immunity framework. Abbe, Shpilka and Ye [1](note/references.bib) survey Reed–Muller codes. Li et al. [22](note/references.bib) study constructions attaining optimal immunity. Our balanced construction uses a prescribed set of exchanges from the Hamming ball, with each of two parties controlling a disjoint pair of rows. Lemma 10 keeps the exact defect $|a\cap b|$ throughout that family, while Theorem 11 optimizes the number of triangular groups for the promise. Kashyap and Thangaraj [18](note/references.bib) analyze tree and trellis realizations of codes. Here each input labels coordinates of an already known code, and the algorithm decides whether each label class is a determining set.

#### Communication and order

Razborov [26](note/references.bib) established a distributional disjointness lower bound. The information argument in Section 6 follows the method of Bar-Yossef et al. [2](note/references.bib). Chakrabarti, Cormode and McGregor [9](note/references.bib) study robust communication bounds for randomly allocated inputs, including applications to random-order streams. Our order argument uses the doubly transitive affine action to place a fixed collection of disjoint address groups against an arbitrary schedule distribution. For a fixed placement we average the sum of squared acceptance gaps over chunk colorings. Grouping indices by their first conflict-free scale then improves the dependence on the advantage.

#### Rank and one-sided information

Clarkson and Woodruff [10, Theorem 5.4 in the full version](note/references.bib) use
indexing in their streaming rank bound. Sun and Wang [32](note/references.bib) study
distributed singularity. Li et al. [24, Corollary 22 of the preprint](note/references.bib)
give a bound for distinguishing ranks $n$ and $n-1$ of a single sum
shared among many players. Sherstov and Storozhenko [30, Theorems 1.1
and 1.2](note/references.bib) give matching bounds for one sum and arbitrary rank gaps
over finite fields, including a quantum lower bound. Theorem 5
concerns classical protocols. Its parameter $M$ counts separate pairs of matrices
with one joint decision. Our proof uses neither single-sum communication
bound as a black box. It adapts the rank witness from [30](note/references.bib) to
control the information charged on high blocks.

Braverman and Weinstein [5](note/references.bib) lower-bound information by the logarithm
of inverse discrepancy under the same distribution. On $\mu_0$ alone
the output is constant, so the full rectangle has discrepancy one.
Kerenidis et al. [19](note/references.bib) relate information cost to a relaxed
partition bound via protocols that can abort. An information lower
bound on a mixture need not specify how much is paid on full inputs.
Chakrabarti et al. [8](note/references.bib) analyze information and corruption under
rectangular distributions. Conditioning a sum to be invertible makes
its two summands correlated.

The one-sided direct sum in [17, Lemma 15](note/references.bib) motivates our
embedding. Their Lemma 16 gives a general conversion from one-sided
cost to cost under a mixed distribution, with an additive term
logarithmic in communication. Here the additive term in the clipping
proof is constant because
$I_{\mu_0}(X;Y)=\log(1/p_0)\le2$. The ingredients are a signed
estimate against products of functions and a bound on the dependence
of the two inputs under the law where information is measured.
This also explains why the log of the full protocol cost does not
enter our estimate when the list of matrices is very long.

#### Learning from samples

A similar memory scale occurs in a different observation model.
Garg, Raz and Tal [14, Corollary 7 of v1](note/references.bib) give a lower bound of
$\Omega(Kn/d)$ bits or $2^{\Omega(n/d)}$ samples for learning a
degree-at-most-$d$ polynomial from independent examples. Here the
stream already contains $2^n$ observations, and only a single rank
decision is required. At $d=1$, the distinction between samples from
the ambient space and from a hidden half-dimensional subspace in
Garg, Kothari and Raz [15](note/references.bib) also has a quadratic memory or
exponential sample tradeoff. Samples of present points do not supply
the intervening absence bits in a permutation chosen by the algorithm.
Constant-pass learning bounds such as [25](note/references.bib) likewise concern
a stream of examples. These comparisons do not yield the product
bound (1).

#### Related uses of the same matrices

Dalai [11](note/references.bib) studies the block structure of incidence matrices
in computing algebraic immunity. Bhandari et al. [4](note/references.bib) determine
vanishing-space dimensions in a random-set regime. Our guarantees are
per labeling, with randomness allowed in the order. In codeword
testing [27](note/references.bib), the stream supplies symbols of a putative codeword.
Our labels indicate which coordinates are visible, and the question
concerns recovery of every possible codeword. Decision diagrams for
matroids [13](note/references.bib) are also related. A bound on a deterministic
representation with a specified order need not bound distributions
of algorithms choosing their own orders.

#### Composition and rank

Suruga [34](note/references.bib) studies amortized communication for solving many
instances. Here there is one answer under a promise on the number
of exceptional blocks. In the symmetric composition theorem of
Sawettamalya [28, Theorem 1.3](note/references.bib) the multiplicative quantity at a
transition from weight zero to one is $\min\{1,M\}=1$. That formula
alone does not supply the factor $M$ in Theorem 5, even
setting aside the promise. Wang [35](note/references.bib) studies a single
singularity decision for integer inputs over the rationals.
The streaming result of [30, Theorem 1.3](note/references.bib) takes entries of an
unknown matrix in row-major order. Our evaluation rows are public.
The unknown entries of the communication instance determine where
its rows occur in the stream.

#### What the current constructions leave open

Theorem 11 bounds triangular exchanges from one Hamming
ball. It gives no upper bound on the size of more general encodings.
The central one-pass gap between $N/\sqrt n$ and $N$ is still open.
For growing degree, our layer construction reserves $3k$ coordinates.
When $d\ge2$, the ratio of its layer count to $\binom n{d-1}$
is at most

$$
\prod_{i=0}^{d-2}\left(1-\frac{3k}{n-i}\right)
 \le \exp(-3k(d-1)/n).
$$

This assumes $n-3k\ge d-1$. Even multiplying by $k^2$, the resulting
count is at most $O((n/d)^2\binom n{d-1})=O(x B_d)$ by maximizing
$u^2e^{-u}$. Tuning the number of coordinates in this construction
alone cannot recover the factor $d$. A different use of the layers
might do better.

For repeated passes it remains open whether the lower bound admits a
matching memory tradeoff. For changing orders, the exponential factor
in (2)–(4) comes from exclusive ownership in the
simulation. For instance, at fixed degree and $r=1$, (3) gives
a vanishing right side after division by $4^q q^3$ when
$q/\log n\to\infty$. We have no matching separation between repeating
and changing the order. An adaptive algorithm can make the schedule
depend on labels, invalidating the starting comparison in both
transfers. Finally, the negative inputs have immunity exactly $d$
even in Corollary 2. A large rank defect at degree $d$
does not by itself imply an immunity gap below $d$.

#### Scope of formal verification

The streaming and communication theorems are paper proofs. This
includes the Fourier and information estimates in
Lemmas 3, 4 and 12, Theorem 5,
the probabilistic comparisons in Section 4 and
Section 8, the extremal argument in Theorem 11,
the assembly of the active layers, the general-field constructions
and concentration argument in Section 9, and the algorithms.
Lean 4 verifies the two-color kernels and dimensions in
Lemmas 9 and 10, balance in Lemma 10, the
threshold equivalence and the exact immunity in those constructions.
It checks the local affine equations for Lemmas 6
and 16, equality of kernel dimensions in (10),
the two-row equations, triangular uniqueness and two finite averaging
steps. The companion
[repository](https://github.com/khanukov/Streaming-Space-Lower-Bounds)
gives the correspondence.

## A. A direct one-pass proof by parity queries

This appendix gives an independent lower bound with explicit dependence
on the error. It does not require the rank information bound.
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

### Lemma 16

For the queried table the two nullities are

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

### Corollary 17 (A separating order)

If all $s=0$ addresses precede all $s=1$ addresses, one pass requires
$S\ge(1-H_2(\varepsilon))Mk^2$ bits. Here $H_2$ denotes binary entropy.

**Proof.** Choose independent uniform matrices and query $u=e_i$. The first part
depends only on the $Mk^2$ bits of data. Given the midpoint state and the
random tape, one can predict any one of them by choosing the appropriate
suffix. Each conditional bit entropy is at most $H_2(\varepsilon)$, since the
error bit and the prediction determine the true bit. Subadditivity and
the state bound give the claim, the usual indexing argument [20](note/references.bib).

### A.1. A general input-independent order

A separating cut is unavailable for a general order. The following
estimate quantifies the cost of predicting a parity without knowing
the query at the cut.

### Lemma 18 (Predicting a parity)

Let $X$ have any distribution on $\mathbb{F}_2^e$ and let $v$ be independent and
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

### Theorem 19 (Finite one-pass bound)

Let $\gamma=1-2\varepsilon>0$. In the parameters of Section A, take
$L$ initial positions with $\theta=L/N$ and $0<\theta\le\gamma/4$.
For any input-independent distribution on permutations and error at most $\varepsilon$,

$$
S\ \ge\ Mk\left(\frac{\theta k}{2}(\gamma-4\theta)^2-4\right).
$$

The right side is positive precisely when $\theta k(\gamma-4\theta)^2>8$.

**Proof.** Draw all entries of $A=(A_T)_{T\in\mathcal{T}}$ independently and fairly.
Apply an independent uniform invertible affine map $\phi$ to the cube.
Let $R$ contain $\phi$ and all algorithm coins, including the order. Run
the first $L$ observations on the placed default table and let $Z$ be its
state. For each $T$ let $I_T$ be the set of indices of data rows in this
prefix and $e_T=|I_T|$. The side information $D$ consists of these sets
and the complete values of all data rows outside the prefix. Let $X$
list the early rows in canonical order.

#### Cost of revealing locations

The address of a row depends on its entries. In particular, conditioning
on the sets $I_T$ need not leave the early rows uniform. Nonetheless, the
sets use $Mk$ bits and, given them, the late values use
$k\sum_T(k-e_T)$ bits. Since $A$ is determined by $(D,X)$ and conversely
$(D,X)$ by $(A,R)$,

$$
H(X\mid R,D,Z)\ge Mk^2-H(D\mid R)-S
 \ge k\sum_T \mathbb{E} e_T-Mk-S .\tag{25}
$$

#### A decoder for each column

Fix $T,j$. Draw $u$ uniformly independently of $(A,R)$.
From $R,D,Z$ and $u$ finish the suffix on the queried table and use its acceptance bit to predict the parity in Lemma 16.
The suffix is determined because the zero data addresses outside the
prefix are given, and all other labels there can be reconstructed. Even
if a query changes the prefix, this still defines a prediction. For fixed
$A,T,j,u$, at most two changed addresses can meet the prefix, with
probability at most $2\theta$ by independence of the placement and tape.
On the complement the simulation is exact. The actual algorithm errs
with probability at most $\varepsilon$ averaged over the tape for each fixed
placed input. By a union bound the decoder's error is at most
$\varepsilon+2\theta$ on average.

Write $\mathcal{D}=(R,D,Z)$, and let $b_{Tj}(\mathcal{D})$ be the decoder's conditional
signed advantage. Thus $\mathbb{E} b_{Tj}\ge\gamma-4\theta$. Given $\mathcal{D}$, the
late part of the parity is known and can be subtracted. The restriction
of $u$ to $I_T$ is uniform and independent of the unknown column
$X_{Tj}$ of length $e_T$. The other coordinates of $u$ are independent
extra randomness. Lemma 18, followed by subadditivity, gives

$$
H(X\mid \mathcal{D})\le Mk+k\sum_T\mathbb{E} e_T
       -\sum_{T,j}\mathbb{E}[e_T b_{Tj}^2].
$$

Combining with (25) yields
$S\ge\sum_{T,j}\mathbb{E}[e_T b_{Tj}^2]-2Mk$.

#### Number of early rows

Fix the data and tape, leaving only $\phi$ random. The $k$ data addresses
of a layer are distinct. Their images are pairwise uniform without
replacement, since the affine group is doubly transitive. Thus
$\mathbb{E} e_T=\theta k$ and $\mathrm{Var}(e_T)\le\theta k$ also
unconditionally. Chebyshev gives
$\Pr[e_T<\theta k/2]\le4/(\theta k)$. No independence between the
decoder's success and this count is needed. Since $|b_{Tj}|\le1$,

$$
\mathbb{E}[e_T b_{Tj}^2]\ge\frac{\theta k}2
 \left((\mathbb{E} b_{Tj})^2-\frac4{\theta k}\right)
 \ge\frac{\theta k}2(\gamma-4\theta)^2-2.
$$

Summing proves the finite bound.

#### Parameters

Set $\gamma=1-2\varepsilon$. For $n/d\ge8192/\gamma^3$ use
$k=\lfloor n/(4d)\rfloor$, $a=n-2k-1$ and
$\theta=\lfloor\gamma N/8\rfloor/N$ in Theorem 19.
Then $a\ge 2d+1$, $\theta\ge\gamma/16$, and $k\ge1024/\gamma^3$.
A uniform $(d-1)$-set misses the $2k+1$ excluded positions with probability
at least $1-(2k+1)(d-1)/n\ge1/4$. Thus

$$
S\ge \frac{\gamma^3}{256}\binom a{d-1}k^2
   \ \ge\ \frac{\gamma^3}{65536}\frac nd\binom{n}{d} .
$$

For smaller $n/d$ use Theorem 8 with $q=r=1$ and $S+1$.

## B. A direct bound for any fixed order

For one fixed permutation a shorter proof gives a useful constant. We include it to isolate the algebraic construction from the extra argument required by random schedules. Write $H_2(x)=-x\log x-(1-x)\log(1-x)$, with $0\log0=0$.

### Proposition 20

For a fixed order, a one-pass algorithm in Theorem 8 requires at least $(1-H_2(\varepsilon))m/16$ bits of state. For lexicographic order the factor $1/16$ may be dropped.

**Proof.** The affine invariance noted in Section 2 lets us move the encoding by any invertible affine permutation of the cube. Choose such a permutation uniformly. Divide the input order into halves of $N/2$ slots. We want all Alice addresses of a coordinate in the first half and all its Bob addresses in the second.

For Lemma 9, two distinct points have uniform distinct images. The required event has probability $N/(4(N-1))$. For the central construction of Theorem 11, the low
sets $P,Q$ have size $d$, $W=P\cup Q$ has size $d+1$, and $V$ adds
to $P$ a point outside $W$. Thus after relabeling coordinates the
differences from $P$ are $e_1+e_2,e_3,e_2$. The four points are
affinely independent. A uniform affine permutation sends them to a uniform ordered affinely independent quadruple, by extension to a basis. The first two images must land in the first half and the third in the second. The fourth must avoid their four-point affine span. At most two points of this span are in the second half, so the probability is at least

$$
\frac12\cdot\frac{N/2-1}{N-1}\cdot\frac{N/2}{N-2}
     \cdot\frac{N/2-2}{N-4}=\frac{N}{16(N-1)}.
$$

Thus some placement separates $k\ge m/16$ coordinates. Fix all other pairs to $(0,0)$. In lexicographic order one can instead separate them all. Use first bit $u$ in Lemma 9 and first bit $d+\sum_j x_j$ modulo two in Theorem 11, extending the latter linear part to a basis.

Give Alice a uniform $k$-bit vector $A$ and Bob a singleton at index $j$. The output reveals $A_j$ up to complementation, and the promise always holds. Alice sends the midpoint state $Z$. For public randomness $R$, including any private coins exposed for this simulation, the binary prediction error implies $H(A_j\mid Z,R)\le H_2(\varepsilon)$ for each fixed $j$. Indeed the prediction and its error bit determine $A_j$. Hence the standard one-way indexing argument [20](note/references.bib) gives

$$
S\ge I(A;Z\mid R)=k-H(A\mid Z,R)\ge k(1-H_2(\varepsilon)).
$$

This proof permits the placement to depend on the fixed order. For a distribution over orders, correctness on each fixed table only controls the average error across orders. Choosing the placement after seeing the sampled order could violate that guarantee.

## C. An elementary proof of the signed estimate

For completeness we derive Lemma 3 using subspace counts
and Parseval. We use the notation of Section 3. The weights
are those of [30, Lemma 3.9](note/references.bib) with the substitution given there.

**Proof.**

#### Interpolation

For the first assertion let $h=\lfloor m/4\rfloor$ and
$J_*=\{\delta\}\cup\{\delta+12+i:0\le i<h\}$.
The largest index is $\delta+11+h\le\delta+m/2=\ell-m/2$,
since $11\le m/4$. Hence every rank used is at least $m/2$.
Set $w_0=1$, put $w_j=0$ outside $\{0\}\cup J_*$, and take

$$
w_j=-\prod_{a\in J_*\setminus\{j\}}\frac{1-Q^a}{Q^j-Q^a}
 \qquad(j\in J_*).
$$

Interpolation at $1$ yields $\sum_j w_j P(Q^j)=0$ for $\deg P\le h$.
The weight at $\delta$ is negative with magnitude at most
$\prod_{s\ge12}(1-2^{-s})^{-1}<2$. For $j=\delta+12+i$ each
factor is at most $(1-Q^{-|a-j|})^{-1}$ in magnitude, with a further
factor $Q^{a-j}$ when $a<j$. The product of denominator corrections
on either side of $j$ is at most four, since

$$
\prod_{s\ge1}(1-Q^{-s})\ge
 \tfrac12\cdot\tfrac34\left(1-\sum_{s\ge3}2^{-s}\right)>1/4 .
$$

The index $a=\delta$ alone saves $2^{-12-i}$. Summing bounds the
tail by $16\sum_{i\ge0}2^{-12-i}=1/128$.

#### Low frequencies

Fix a nontrivial additive character $\psi$ of the field. For instance,
compose any nonzero linear functional to its prime subfield with a
nontrivial character there. Put $H(Z)=w_j/p_j$ on nullity $j$.
Use the entrywise dot product and normalized coefficients
$\widehat H(D)=\mathbb{E}_Z H(Z)\overline{\psi(D\cdot Z)}$.
The characters indexed by $D$ are distinct by nondegeneracy, and
invariance under invertible changes of bases makes the coefficients
constant on each rank.

For an $s$-space $W\le\mathbb F_Q^\ell$, $0\le s\le h$, the conditional
probability that $ZW=0$ at nullity $j$ is

$$
\prod_{i=0}^{s-1}\frac{Q^j-Q^i}{Q^\ell-Q^i}.
$$

Indeed the kernel is a uniform $j$-space, and the ratio counts ordered
independent vectors. This polynomial in $Q^j$ has degree $s$, so
$\mathbb{E} H(Z)[ZW=0]=0$. The Fourier coefficients of the indicator equal
$Q^{-\ell s}$ on matrices whose rows lie in $W$, and zero elsewhere.
This follows by summing a character on the subspace with rows in
$W^\perp$. As $W$ is a field-linear space the character annihilator
is the ordinary orthogonal complement. Induct on $s$ starting at
zero. Frequencies of smaller rank already vanish, and the remaining
rank-$s$ terms in this support are nonempty and equal. Thus
$\widehat H(D)=0$ for $\operatorname{rank} D\le h$.

#### High frequencies

Fix $D$ of rank $t>h$ and a supported matrix rank $z=\ell-j$.
Then $t>m/4$ and $z\ge m/2$. Generate a uniform rank-$z$ matrix
as $UV$ using independent uniform full-rank factors of sizes
$\ell\times z$ and $z\times\ell$. For a given product, the columns
of $U$ form an ordered basis of its image. Each basis determines $V$
uniquely. Thus every product has $|\mathrm{GL}_z(\mathbb F_Q)|$ factorizations.

Set $u=\operatorname{rank}(U^\top D)$ and $v=\lfloor m/8\rfloor$. Before conditioning
$U$ on full rank, its columns are independent and uniform. The map
$x\mapsto x^\top D$ has equal fibers over the row space of $D$. Thus
the $z$ rows of $U^\top D$ are independent uniform points of a
$t$-space. At most $4Q^{v(t-v)}$ subspaces have dimension $v$, by
counting ordered bases. For each, the chance all these rows lie in
it is $Q^{-z(t-v)}$. Conditioning on full rank costs at most four,
because the probability is $\prod_{i=0}^{z-1}(1-Q^{i-\ell})>1/4$.
A union bound gives

$$
\Pr[u\le v]\le16Q^{-(z-v)(t-v)}\le16Q^{-3m^2/64}.
$$

For fixed $U$, the character becomes the character at $U^\top D$ on
$V$. The density of the full-row-rank law of $V$ relative to uniform
has squared norm at most four. Its Fourier coefficients are equal at
each rank. There are at least $Q^{u(z+\ell-u)}/16$ frequencies of
rank $u$. The two full-rank factors of inner dimension $u$ have at
least $Q^{zu}/4$ and $Q^{u\ell}/4$ choices, and each product has at
most $Q^{u^2}$ factorizations. Parseval bounds the magnitude of the
conditional character average by $8Q^{-u\ell/2}$. For $u>v$ this is at
most $8Q^{-m^2/16}$. As $\sum_j|w_j|<4$ we obtain

$$
|\widehat H(D)|\le96Q^{-3m^2/64}\le Q^{-m^2/32}.
$$

#### Small positive rank over large fields

For the second assertion the zero frequency cancels. For $D\ne0$
and any $z\ge1$ the chance that $U^\top D=0$ is at most $4/Q$,
using the first column before conditioning and the same factor four.
Otherwise the character on an unrestricted $V$ has mean zero.
Conditioning $V$ to have full row rank changes its mean by at most
twice the failure probability, at most $2\sum_{i\ge1}Q^{-i}\le4/Q$.
The absolute average at either rank is at most $8/Q$, giving $16/Q$
for the difference.

#### From coefficients to functions

Under independent uniform inputs, Fourier inversion gives

$$
\sum_j w_j\mathbb{E}_{\mu_j} f(X)g(Y)=\mathbb{E} H(X+Y)f(X)g(Y)
   =\sum_D\widehat H(D)\widehat f(-D)\widehat g(-D).
$$

Cauchy–Schwarz and Parseval give both assertions.

## References

See the [numbered list](note/Streaming-AI-short.pdf) and [BibTeX database](note/references.bib).

## AI Disclosure

OpenAI ChatGPT and Codex contributed to all sections of this manuscript,
including mathematical constructions, proofs, literature searches,
checking, drafting, typesetting and the Lean and Python software.
Two other AI tools, identified by the author as Opus 5.5 and Gemini Neon,
provided feedback on drafts. Suggestions included storing basis addresses,
layered indexing, using triangular exchanges, combining matrix layers
with a direct sum, larger rank defects, and the matroid interpretation.
Other feedback concerned random colorings, the mixture estimate, and
the need for polynomial-time updates.
Feedback supplied on earlier drafts also motivated a review of the
information-complexity literature and the extension to general fields.
Further AI-assisted feedback identified the exact rank specialization,
the Kneser graph comparison and the connection with sample-based learning,
and suggested seeking another application of the transfer.
The author bears full responsibility for checking every mathematical
argument, including the steps outside the formal development, and for
the originality, citations and presentation of the work.
