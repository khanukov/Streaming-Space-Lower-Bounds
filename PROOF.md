# Streaming Space Lower Bounds for Algebraic Immunity

**Dmitry Khanukov** · Revision 4 · 27 December 2026

[Typeset article](note/Streaming-AI-short.pdf) · [Source](note/Streaming-AI-short.tex) · [Formalization map](VERIFICATION.md)

## Abstract

<!-- tex-sha256 b650faa8784f614cc74ffd7e72ae363d302cf100174a6c2c9baed149c27ab132 -->

A stream labels every row of a known binary Reed–Muller evaluation matrix.
Deciding whether both classes span is equivalent to testing whether the
algebraic immunity of a Boolean function exceeds $d$. For $1\le d<n/2$,
$p$ passes over the same permutation with $S$ state bits require
$p(S+1)=\Omega_\varepsilon((n/d)\binom{n}{d})$ at fixed worst-case error $\varepsilon<1/2$.
The permutation may have any input-independent distribution. For fixed
positive degree the one-pass complexity is therefore
$\Theta_{d,\varepsilon}(n^{d+1})$ bits. A deterministic algorithm attains this
bound with polynomial time per observation.

We also determine the two-party communication cost of distinguishing $M$ binary
matrix sums of rank $R$ from one of rank $m<R$ and the others of
rank $R$. For $R\ge2$ and fixed error strictly between zero and one half the cost is
$\Theta(M(1+m^2))$ bits. A sampling argument transfers the lower bound to a stream in
which a row's values determine its address. At $n=2d+1$ the lower bound
holds for balanced tables and a defect of one in each class. We determine
the maximum size of a triangular exchange construction for this case.
We also give bounds for schedules with bounded read multiplicity.

## 1. Introduction

Given a code and a partition of its coordinates, does each part separately
determine every codeword? For a linear code this asks whether both parts
span the row matroid of an evaluation matrix. The rows and their addresses
are known in advance. A stream reveals a single label at each address.
The question is how much information about previous labels must survive
until the end of the stream.

For binary Reed–Muller codes the same question has a second formulation.
A truth table partitions the Boolean cube into two classes. If a nonzero
low-degree polynomial vanishes on one of them, its values there agree
with the zero polynomial. The least such degree is the algebraic immunity
of the function [4](note/references.bib). Efficient offline algorithms are
known [8](note/references.bib). The streaming problem isolates the cost of retaining
enough information to decide the threshold, even with unrestricted
computation and a choice of read order.

An independent subset of each class suffices. Each row can be stored by
its $n$-bit address. At fixed degree we show that this elementary
representation has optimal space up to a constant. The lower bound
persists as a pass–space product when a random order is reused. Even
a single lost dimension must be detectable. Conversely, the same asymptotic lower bound holds
for a prescribed linear rank defect.

#### Why a rank lower bound needs a transfer

For an explicit matrix, one can give some rows to Alice and the rest
to Bob. Here a matrix row is encoded by marking one of many possible
positions. Its values determine where it will be read. A reduction that
first fixes the algorithm's random tape and then selects a difficult table
for that tape need not preserve worst-case error. We encode many matrices,
use additional coordinates to choose row locations, and compare the
simulation with a table law independent of the tape. In every full-rank
layer the simulation has the exact reference law after averaging the
location choices. Only a single defective layer can contribute to the
error of this comparison.

#### Organization

Section 2 gives the statements and the deterministic upper
bound. Section 3 proves an information bound for rank on
full inputs and a direct sum. Section 4 transfers it when
enough rows are available. Sections 5–7 treat
disjointness and the central degree. Section 8 completes
the bounded-read analysis when few rows are available. Appendices
A–B give shorter one-pass proofs with explicit
constants.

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

### Theorem 1 (Space and passes)

Let $1\le d<n/2$ and fix worst-case error $0\le\varepsilon<1/2$.
Write $B=\binom{n}{d}$ and $x=n/d$. For one permutation repeated $p$ times,

$$
p(S+1)=\Omega_\varepsilon(xB).\tag{1}
$$

A deterministic algorithm uses $O(K\log(eN/K))$ bits in one pass
and polynomial time in $n,K$ per label. For each fixed $d\ge1$ the
one-pass space complexity is $\Theta_{d,\varepsilon}(n^{d+1})$ bits.

More generally, for a word of read multiplicity $q$ repeated $r$ times,
there is a constant $C_\varepsilon$ such that

$$
4^q q^2 r(S+1)=\Omega_\varepsilon(xB) \qquad  (x\ge C_\varepsilon q),\tag{2}
$$

$$
4^q q^3 r(S+1)=\Omega_\varepsilon(xB) \qquad  (n\ge2d+2),\tag{3}
$$

$$
16^q q^2 r(S+1)=\Omega_\varepsilon(B) \qquad  (n=2d+1).\tag{4}
$$

For every lower bound it suffices to distinguish nullities $(0,0)$
from $(1,0)$ when $n\ge2d+2$, or $(1,1)$ when $n=2d+1$. In the
central case all inputs can be balanced. In either case the negative
instances have $\mathrm{AI}(f)=d$.

### Corollary 2 (Larger rank defects)

Fix $d\ge1$ and $0<c<1/2$. For every prescribed integer
$1\le\delta\le cn$, distinguishing $(0,0)$ from $(\delta,0)$
on a repeated permutation requires
$p(S+1)=\Omega_{c,d,\varepsilon}(n^{d+1})$ for sufficiently large $n$.
More generally, there is a constant $\lambda_{c,d}>0$ such that for
all positive integers $g\le\lambda_{c,d} n^{d-1}$ the promise
$(0,0)$ versus $(g\delta,0)$ requires
$p(S+1)=\Omega_{c,d,\varepsilon}(n^{d+1}/g)$.
The negative instances still have $\mathrm{AI}(f)=d$.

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
reversed polynomial order [3, 18](note/references.bib). The coefficient at index
$h+1$ is $\det D$. Iterate a single row vector by multiplication with $H$,
using two buffers. The vectors and polynomials cost $O(K)$ bits. Each
determinant takes $O(K^4)$ entry evaluations and field operations.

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

## 3. The cost of finding one defective matrix sum

Alice and Bob each hold a list of matrices. The protocol must accept
if every pairwise sum is invertible and reject if exactly one sum has
a prescribed positive nullity. Revealing information on a defective
input alone would not suffice to charge every block. We measure
information on the input law where all sums are invertible.

### 3.1. A signed estimate for binary rank

In this section let $\delta\ge1$ and $m=\ell-\delta\ge96$.
Thus $m$ denotes the smaller of the two promised ranks. On the additive
group $G=\mathbb{F}_2^{\ell\times\ell}$ write $U_G$ for the uniform law and $\mu_j$
for the law of independent uniform $X,Y$ conditioned on $X+Y$ having
nullity $j$. Each marginal is uniform. We use a rank-symmetric signed
measure, in the spirit of the witnesses in [17, Section 3](note/references.bib).
The proof below gives the normalization needed for the information bound.

### Lemma 3

There are real weights $w_j$ with $w_0=1$, $-2<w_\delta<0$ and
$\sum_{j\ne0,\delta}|w_j|\le 1/128$ such that, for all real functions on $G$,

$$
\left|\sum_j w_j\,\mathbb{E}_{\mu_j} f(X)g(Y)\right|
 \le 2^{-m^2/32}\|f\|_2\|g\|_2 ,
$$

where the two norms use $U_G$.

**Proof.** Let $h=\lfloor m/4\rfloor$ and $J=\{\delta\}\cup \{\delta+12+i:0\le i<h\}$. Put $w_j=0$ outside $\{0\}\cup J$ and

$$
w_j=-\prod_{a\in J\setminus\{j\}}\frac{1-2^a}{2^j-2^a}
 \quad (j\in J).
$$

Lagrange interpolation at $1$ gives $\sum_j w_j P(2^j)=0$ for
$\deg P\le h$. The magnitude of $w_\delta$ is bounded by
$\prod_{s\ge12}(1-2^{-s})^{-1}<2$. For $j=\delta+12+i$, each factor
is bounded by $(1-2^{-|a-j|})^{-1}$ times $2^{a-j}$ if $a<j$,
or times one otherwise. Each side of $j$ contributes a denominator
factor at most four since $\prod_{s\ge1}(1-2^{-s})>1/4$ (separate the
first two factors and bound the remaining product below by
$1-\sum_{s\ge3}2^{-s}$). The factor from $a=\delta$ alone saves
$2^{-12-i}$. Hence the tail is at most $16\sum_{i\ge0}2^{-12-i}=1/128$.

Let $H(Z)=w_j/p_j$ on nullity $j$, where $p_j$ is its uniform probability.
Use normalized Fourier coefficients $\widehat H(D)=\mathbb{E}_Z H(Z)(-1)^{D\cdot Z}$
with entrywise dot product. They depend only on $\operatorname{rank} D$ by change of
basis. For a fixed $s$-space $W\le\mathbb{F}_2^\ell$, $0\le s\le h$, the probability
that $ZW=0$ conditional on nullity $j$ is
$\prod_{i=0}^{s-1}\frac{2^j-2^i}{2^\ell-2^i}$ by counting ordered independent
vectors. It is a polynomial of degree $s$ in $2^j$. Thus
$\mathbb{E} H(Z)[ZW=0]=0$. The indicator has Fourier coefficients $2^{-\ell s}$
on matrices with rows in $W$, zero elsewhere. Induction on $s$ now gives
$\widehat H(D)=0$ for rank at most $h$, since rank $s$ occurs in this support.

For frequencies of rank $t>h$, bound the character average separately
at every supported matrix rank $z=\ell-j$. We have $z\ge m/2$ and
$t>m/4$. Generate a uniform matrix of rank $z$ as $UV$, using independent
uniform full-rank factors of dimensions $\ell\times z$ and $z\times\ell$.
All matrices in the orbit have the same number of factorizations. Fix
a frequency $D$ and set $u=\operatorname{rank}(U^\top D)$, $v=\lfloor m/8\rfloor$.
Before conditioning $U$ on full rank, the $z$ rows of $U^\top D$ are
independent uniform points in a $t$-space. There are at most
$4\cdot 2^{v(t-v)}$ subspaces of dimension $v$, by counting their
ordered bases. The full-rank conditioning costs a factor at most four.
Hence

$$
\Pr[u\le v]\le16\cdot2^{-(z-v)(t-v)}
              \le16\cdot2^{-3m^2/64}.
$$

For fixed $U$, the character at $D$ becomes the character at $U^\top D$
on $V$. The density of the full-row-rank law of $V$ relative to uniform
has squared norm at most four. Its Fourier coefficients are equal at
each rank. There are at least $2^{u(z+\ell-u)}/16$ frequencies of rank
$u$, by factoring them into full-rank matrices with inner dimension $u$.
Indeed the factors have at least $2^{zu}/4$ and $2^{u\ell}/4$ choices
and each product has at most $2^{u^2}$ factorizations, one per choice
of basis of its image. Parseval therefore bounds the conditional character
average in magnitude by $8\cdot2^{-u\ell/2}$, at most
$8\cdot2^{-m^2/16}$ for $u>v$. Since $\sum_j |w_j|<4$, we obtain

$$
|\widehat H(D)|\le96\cdot2^{-3m^2/64}\le2^{-m^2/32}.
$$

Under independent uniform inputs,

$$
\sum_j w_j \mathbb{E}_{\mu_j} f(X)g(Y)=\mathbb{E} H(X+Y)f(X)g(Y)
   =\sum_D\widehat H(D)\widehat f(D)\widehat g(D).
$$

Cauchy–Schwarz and Parseval finish the proof.

### 3.2. Information on full-rank inputs alone

### Lemma 4

A protocol distinguishing $\mu_0$ from $\mu_\delta$ with error at most
$1/8$ under each law has internal information cost at least $m^2/256$
under $\mu_0$. Its answer is included in the transcript.

**Proof.** Let $T$ include public coins and all messages. For finite inputs and bounded
communication we may work with finite protocols, grouping coins by strategy.
Run the protocol also off the promise, with an arbitrary fixed timeout at
the cost bound. Conditional on each public choice, a leaf factors into
a product of two probabilities, since private tapes are independent.
Consequently

$$
\Pr[T=t\mid x,y]=q_t f_t(x)g_t(y),
$$

where $q_t$ is the transcript mass under independent uniform inputs and
both nonnegative factors have uniform mean one. Omit zero-mass leaves.
Put $s=\lfloor m^2/64\rfloor$. Clip each factor at $2^s$. The clipped
norms are at most $2^{s/2}$ since the clipped mean is at most one. Let $a_j$ be the acceptance probability for
the full-rank answer under $\mu_j$, summed with these clipped likelihoods.
By Lemma 3 and $\sum_t q_t=1$,

$$
a_0\le 2a_\delta+1/128+2^{s-m^2/32}
       \le 1/4+1/128+2^{-m^2/64}.
$$

Here $0\le a_j\le1$ even off the promise. True full-rank acceptance is at
least $7/8$. Under the actual joint law $P$ of $(X,Y,T)$ on $\mu_0$ the
event $E=\{f_T(X)>2^s\ \text{or}\ g_T(Y)>2^s\}$ therefore has mass at
least $1/2$. Under $Q=U_G\otimes U_G\otimes P_T$ its probability is at
most $2^{1-s}$ by Markov's inequality at each leaf. Binary data processing
gives

$$
I_{\mu_0}(XY;T)+\log(1/p_0)=D_{\mathrm{KL}}(P\Vert Q)\ge (s-1)/2-1.
$$

Indeed $D_{\mathrm{KL}}(P\Vert Q)\ge P(E)\log(1/Q(E))-1$. Here
$I_{\mu_0}(X;Y)=\log(1/p_0)\le2$ since
$p_0=\prod_{i=1}^{\ell}(1-2^{-i})>1/4$. Internal information
$I(X;T\mid Y)+I(Y;T\mid X)$ equals
$I(XY;T)-I(X;Y)+I(X;Y\mid T)$. It is at least
$(s-1)/2-5\ge m^2/256$.

### Theorem 5 (One defective block)

Alice and Bob each hold $M$ binary square matrices of order $\ell$.
Fix $0\le m<R\le\ell$ with $R\ge2$. Distinguish the case where every
corresponding sum has rank $R$ from the case where one has rank $m$
and all others rank $R$. For fixed $0<\varepsilon<1/2$, the public-coin
communication complexity at worst-case error $\varepsilon$ is

$$
\Theta_\varepsilon\big(M(1+m^2)\big).
$$

The lower bound holds also for zero error.

**Proof.**

#### Lower bound for $m\ge96$

For both lower bounds it suffices to prove the case $R=\ell$, since
order-$R$ instances embed into order $\ell$ by padding with zero rows
and columns. Put $\delta=\ell-m$ in that case. Amplify to error $1/8$ at constant
cost and use the one-sided direct sum argument [9](note/references.bib).
Under $\mu_0^{\otimes M}$ embed coordinate $i$ by
publicly drawing $X_{<i},Y_{>i}$. Bob privately draws $Y_{<i}$ conditional
on $X_{<i}$ and Alice draws $X_{>i}$ conditional on $Y_{>i}$. All other
blocks are full. For the original transcript $T$ including public coins, the
embedded information from Alice is $I(X_i;T\mid Y_i,X_{<i},Y_{>i})$.
Adding $Y_{<i}$ to the conditioning can only increase it by conditional
independence. Indeed one first appends $Y_{<i}$ to the transcript,
which can only increase information, then moves it to the conditioning
by the chain rule at zero cost. Use $X_{>i}$ in the other direction. The chain rules in
opposite orders bound the sum of embedded costs by
$I(X^M;T\mid Y^M)+I(Y^M;T\mid X^M)$, at most twice the amplified bit cost
since public coins are independent. Apply Lemma 4 to each coordinate.

#### Lower bound for $m<96$

We need $\Omega_\varepsilon(M)$ bits. Encode one pair of bits per block so
that the four sums in order $00,01,10,11$ are $I,P,Q,I+P+Q$. This is
realized by Alice's choices $0,I+Q$ and Bob's choices $I,P$. For
$\delta\ge2$ use a $\delta$-dimensional subspace on which $P$ is a
direct sum of companion matrices of $x^2+x+1$ and $x^3+x+1$.
Every integer at least two is a sum of twos and threes. Neither
polynomial vanishes at zero or one, so $P$ and $Q=I+P$ are invertible
there. Take both matrices equal to the identity on the remaining
coordinates. For $\delta=1$ instead take the first two coordinates with
$P=\left(\begin{matrix}0&1\\1&0\end{matrix}\right)$ and
$Q=\left(\begin{matrix}1&1\\0&1\end{matrix}\right)$, again
using identity elsewhere. In each case only the last sum loses rank,
by exactly $\delta$. The unique-intersection lower bound follows
from Lemma 12 below with all gaps at least $1-2\varepsilon$.

#### Upper bound

Set $s=m+1$. On the current sum $Z$ repeat trials with independent
uniform binary matrices $L,H$ of sizes $s\times\ell,\ell\times s$.
Alice sends her contribution to $LZH$ and Bob reports whether it is
invertible. A rank-$m$ block can never pass. At rank $R$ the columns
of $ZH$ are independent uniform samples in an $R$-space, linearly
independent with probability greater than $1/4$. Conditional on this
event $LZH$ is uniform square and invertible with probability greater
than $1/4$. Move to the next block at the first success. With all
ranks high the expected total number of trials is at most $16M$.
Accept only on completing the list within $\lceil16M/\varepsilon\rceil$ trials.
Markov's inequality gives the error bound using a single budget for
the whole list.

The restriction $R\ge2$ is necessary for a uniform statement.
For scalar bits the parity of all sums already distinguishes one zero
from no zeros with constant communication.

#### Several low ranks

For $1\le h\le M$ the cost is $\Theta_\varepsilon((M/h)(1+m^2))$ when all
ranks are at least $R$ or at least $h$ ranks are at most $m$.
Repeat each of $\lfloor M/h\rfloor$ blocks $h$ times and pad with
known high ranks for the lower bound. For the upper bound, sample
$\lceil (M/h)\ln(2/\varepsilon)\rceil$ blocks uniformly with replacement.
The probability of missing every low rank on a negative input is at
most $\varepsilon/2$. Run the budgeted test above on the sample at error
$\varepsilon/2$. Any one low rank prevents completion regardless of the others.

## 4. From sums of matrices to a stream

We first prove the bound when each matrix has many rows relative to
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

Let $\gamma=1-2\varepsilon$, $\tau=2^{-q}$ and $L=\lceil16q^2/\gamma\rceil$.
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
to (6). One can fix such a coloring using only the tape.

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
$2^k$ payloads and both classes give the third. A zero class fraction
requires no estimate.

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
64\,2^{-k}/\tau+128/(k\tau).\tag{9}
$$

Indeed, use (8), then apply Chebyshev to each count of
mean $k\tau/16$ and variance at most the mean.
We select the first $\ell$ slots for each player independently of
the matrix entries. There is no prescribed matching of slot pairs.

Take the inputs $A,B$ of one block of Theorem 5.
If either count is insufficient, generate an independent full-rank
matrix publicly for this layer. Otherwise order the public slots
first and the selected Alice and Bob slots last, undoing this ordering
after the next display. Write $h=k-2\ell$. Use fresh independent
public uniform $R,S_0\in\mathrm{GL}_\ell(\mathbb{F}_2)$, $Q\in\mathrm{GL}_k(\mathbb{F}_2)$ and independent
uniform rectangular $C,E_0\in\mathbb{F}_2^{\ell\times h}$. Place the rows of

$$
D=\begin{pmatrix}
 I_h&0&0\\
 C&R&RA\\
 E_0&S_0&S_0 B
 \end{pmatrix}Q .\tag{10}
$$

Only the middle rows require Alice's input and only the last rows
require Bob's. All unselected slots are public regardless of their flags.

### Lemma 7

The nullity of (10) equals that of $A+B$. Its law for full
rank is uniform. For nullity $\delta>0$ its distance in total variation
from the uniform rank-$(k-\delta)$ law is at most $2^{1+\delta-\ell}$.
These assertions hold conditional on every successful pattern of flags.

**Proof.** Before the change of variables by $Q$ the right kernel consists of
$(0,Ay,y)$ with $(A+B)y=0$. For full rank right multiplication makes
the law uniform. For the other case let $W$ be the left kernel of $A+B$.
Before multiplying by $Q$ each left relation has the form

$$
(uR^{-1}C+uS_0^{-1}E_0,\ uR^{-1},\ uS_0^{-1})\qquad(u\in W).
$$

The two maps on $W$ into the last two coordinate blocks are independent
uniform injections, by extension of bases. Conditional on them, the
first component is a uniform linear map into $\mathbb{F}_2^h$, since the restriction
of the random map $C$ to the first image is uniform. Thus the relation
space is uniform among $\delta$-spaces projecting injectively onto
their images in both selected blocks. Indeed each such space has exactly
$|\mathrm{GL}_\delta(\mathbb{F}_2)|$ parametrizations by $W$. For a fixed left kernel
the right action is transitive, since any isomorphism between the images
of the two induced quotient injections extends to the whole target.

A uniform $\delta$-space fails a given injectivity condition with probability
at most the expected number of its nonzero vectors vanishing in that block,

$$
(2^\delta-1)\frac{2^{k-\ell}-1}{2^k-1}\le 2^{\delta-\ell}.
$$

Sum over the two blocks. Conditioning on the two injectivity conditions
costs precisely their combined failure probability in total variation.

#### Why the error is independent of the number of layers

For comparison, draw the same tape, placement, coloring and flags.
Use independent reference matrices regardless of flags and apply
the same padding kernels. Forgetting the flags gives the reference law
by (7). Conditional on the flags the actual simulation
matches it exactly in every full layer, even on the public fallback.
Only the defective layer can differ. Its index is fixed by the input
of the communication problem before the tape is sampled. By
(9), Lemma 7 and contraction under the padding kernels,
the simulated worst-case error is at most

$$
\varepsilon+64\,2^{-k}/\tau+128/(k\tau)+2^{1+\delta-\ell}.\tag{11}
$$

Choose $H_\varepsilon$ sufficiently large that $k\tau\ge H_\varepsilon$ implies
$\ell\ge192$ and (11) stays bounded away from $1/2$ for
$1\le\delta\le\lfloor\ell/2\rfloor$. This is uniform in $q$ since
$1/\tau\le k/H_\varepsilon$. Theorem 5 with $R=\ell$ and $m=\ell-\delta$ now yields

$$
rL(S+1)=\Omega_\varepsilon(M\ell^2)=\Omega_\varepsilon(Mk^2\tau^2).\tag{12}
$$

#### Parameters

For the main bounds take $k=\lfloor n/(16d)\rfloor$,
$a=n-3k$ when $n/d\ge32$. Then $a\ge2d+1$, $k\ge n/(32d)$ and

$$
M\ge\left(1-\frac{3k(d-1)}n\right)\binom n{d-1}
 \ge\frac{d}{2n}\binom{n}{d}\tag{13}
$$

by a union bound on the excluded coordinates. Thus (12)
proves (2) whenever $x\ge32H_\varepsilon\,2^q$.

### 4.5. A large prescribed defect for repeated permutations

**Proof of Corollary 2.**
Choose constants $0<\alpha<1$, $0<\beta<1/2$ with $\alpha\beta>c$.
Use $k=\lfloor\alpha n\rfloor$, $\ell=\lfloor\beta k\rfloor$ and
$b=\lceil(2d+4)\log n\rceil$. Then $a=n-k-b=\Theta_c(n)$,
$M=\Theta_{c,d}(n^{d-1})$ and $\ell-\delta=\Omega_c(n)$.
Split a permutation in half and give the two halves to Alice and Bob.
Use this same split on every pass.

Here we can afford a small approximation error across *all* slots.
In the reference experiment, conditional on the matrices, placement
and tape, first expose which half each padded point belongs to, then
choose its padding uniformly in that half. The half choices are
independent with parameters $p_A(w)$. Replace them by independent fair
flags. Use the same conditional padding rule, omitting a point if
there is no admissible padding. This last convention is only needed
on the side of the comparison with fair flags. Conditional total
variation is at most the sum of $|p_A(w)-1/2|$ over slots, by coupling
one choice at a time. Before this exposure the reference matrices are
independent of $\phi$. Thus the variance estimate in (8)
bounds the mean total variation by $Mk\,2^{-b/2}=o(1)$.

On these fair flags use (10) with the first $\ell$ slots
of each owner, falling back to a public full matrix if necessary.
The chance of insufficient slots in a specified layer is
$2^{-\Omega_c(k)}$. Indeed for either count $D$ and any $t>0$,
$\Pr[D\le\beta k]\le (e^{t\beta}(1+e^{-t})/2)^k$ by Markov's
inequality. The base is one at zero with negative derivative there.
Conditional on every flag pattern the matrix law is exact on full
layers. One defective layer costs at most
$2^{-\Omega_c(k)}+2^{1+\delta-\ell}=2^{-\Omega_c(n)}$ in mean total
variation by Lemma 7. The padding rule including omissions is a common
randomized map, so it cannot increase this distance. Each player can
compute the union of the points in its own half locally. The reference
experiment always satisfies the promise. Coupling the final answers
to it gives error at most $\varepsilon+o(1)$ even if an omitted point
would violate the promise. Apply Theorem 5 with communication
at most $2p(S+1)$.

For $1\le g\le M$ group the layers into
$\lfloor M/g\rfloor$ disjoint groups of $g$, filling unused layers at
full rank. Embed the same communication block independently in every
layer of its group with fresh randomness. The reference uses independent
matrices in all layers, with exactly the defective group at nullity
$\delta$ per layer on a negative input. Given the communication input,
the conditional comparisons just proved add over the $g$ exceptional
layers. Their total cost remains $o(1)$ since $M$ is polynomial in $n$.
Lemma 6 gives the asserted nullities and exact immunity.
Now $\lfloor M/g\rfloor\ge M/(2g)$, so Theorem 5 gives the
stated bound with any $\lambda_{c,d}>0$ small enough that
$\lambda_{c,d} n^{d-1}\le M$ for all sufficiently large $n$.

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

At $n=2d+1$, $K(n,d)=N/2$. A table with both ranks full must be balanced. In Lemma 9 the weight can depend on the inputs even when $h=0$. The next construction keeps the weight fixed by exchanging one row in each of two pairs. Basis exchange is familiar in constructions of functions of optimal immunity [12](note/references.bib). Here the two choices must be separately readable by the two parties, and every simultaneous collision must cost one rank.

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
Li, Kan and Futatsugi [13](note/references.bib). We recall the inversion formula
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

### Theorem 11

The largest square unit triangular submatrix of $H$, with arbitrary row
and column order, has size $\binom{2d}d$. Consequently the maximum number
of disjoint two-low, two-high groups with block triangular exchange matrix
and nonsingular binary $2\times2$ diagonal blocks is
$m_* = \tfrac12\binom{2d}d$. This number is attained with diagonal blocks
$\left(\begin{matrix}1&0\\1&1\end{matrix}\right)$.

**Proof.** Take disjoint auxiliary sets $D_i$ of sizes $2^i$ outside the original
coordinates. Let $D(c)$ be the union over the set bits of $c$.
Write $A_e=e\cup D(c)$ and $B_f=([n]\setminus f)\cup D(s)$.
Both have size $d$, and (15) says $H_{f,e}=1$ exactly when
$A_e\cap B_f=\varnothing$. A triangular submatrix is a skew set-pair
system [16, Corollary 4.4](note/references.bib). To see the bound, assign distinct real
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
126 groups in place of 70. The triangular construction need not realize
nullity equal to the intersection size for multiple collisions.

## 6. A communication estimate

We now prove Theorem 8. We need a distribution fixed independently of the read order. A worst-case disjointness lower bound [15](note/references.bib) applied after fixing the order would allow the input to depend on it. The next estimate is a version of the information and cut-and-paste argument of Bar-Yossef et al. [2, Lemma 6.3](note/references.bib). We give details to track the average over coordinates.

Reuse the symbols $\mu_i$ here and in Section 8 for bit distributions. Under $\mu_0$ all pairs $(a_i,b_i)$ are independent. All $D_i,Z_i$ are mutually independent fair bits. Selector $D_i$ chooses which party gets $Z_i$, with the other bit zero. Under $\mu_i$, pair $i$ is replaced by $(1,1)$, and all other pairs retain their independent laws. Write $\Delta_i$ for the absolute difference of acceptance probabilities under $\mu_i$ and $\mu_0$.

### Lemma 12

For any deterministic two-party protocol with transcript length at most $C$ bits, including the output bit, $\sum_{i=1}^m\Delta_i^2\le 25\ln(2)C\le25C$. The same bound holds with independent public randomness.

**Proof.** Use $\mathcal{H}(P,Q)^2=1-\sum_t\sqrt{P(t)Q(t)}$ for Hellinger distance. It is Euclidean distance between square roots divided by $\sqrt2$. Cauchy–Schwarz gives $\mathrm{TV}\le\sqrt2 \mathcal{H}$. For equiprobable laws $P,Q$ of a transcript conditioned on a fair bit $Z$, let $M=(P+Q)/2$. Jensen's inequality for $-\ln$ yields
$D_{\mathrm{KL}}^{\mathrm{nat}}(P\Vert M)\ge-2\ln\sum_t\sqrt{P(t)M(t)}\ge2\mathcal{H}^2(P,M)$.
The triangle inequality via $M$ now gives $\mathcal{H}^2(P,Q)\le 2\ln(2) I(Z;\text{transcript})$, with information in bits.

Fix $i$ and $D_{-i}$. Let $P_{uv}$ be the transcript law with pair $i$ fixed to $(u,v)$. The remaining inputs of the two parties are independent under this conditioning. Each transcript has a rectangular preimage, since each successive message restricts just one side for a fixed history. Hence pointwise $P_{00}P_{11}=P_{01}P_{10}$. Writing $\alpha=\mathcal{H}(P_{00},P_{10})$ and $\beta=\mathcal{H}(P_{00},P_{01})$ gives

$$
\mathcal{H}(P_{00},P_{11})=\mathcal{H}(P_{01},P_{10})\le\alpha+\beta.
$$

Under $\mu_0$ the conditional law is $M_0=P_{00}/2+(P_{10}+P_{01})/4$. Inserting $P_{00}$ between this mixture and $P_{11}$ gives

$$
\mathrm{TV}(M_0,P_{11})\le \tfrac14\sqrt2(\alpha+\beta)+\sqrt2(\alpha+\beta)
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

Divide the base word of length $M_{\mathrm{w}}\le qN$ into $L\ge1$ consecutive chunks whose sizes differ by at most one, allowing empty chunks. Call $i$ bad if a chunk contains both an Alice and a Bob address of $i$. Write $B_L$ for the number of bad indices and put $F=t^2q^2$. Then

$$
\mathbb{E} B_L\le 2Fm/L.\tag{17}
$$

Fix the tape and a cross-party address pair. Its images are uniform distinct points by double transitivity. Given the first image, at most $q$ chunks contain it. For $M_{\mathrm{w}}>0$ these chunks contain at most $q(\lceil M_{\mathrm{w}}/L\rceil-1)$ other distinct points in total. Thus the collision probability is at most $qM_{\mathrm{w}}/(L(N-1))\le 2q^2/L$. For $M_{\mathrm{w}}=0$ there are no collisions. Sum over at most $t^2$ pairs per index.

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
\mathbb{E} |G_j|\le \mathbb{E} B_{L_{j-1}}\le 4m\,2^{-j}.
$$

In particular $L_j \mathbb{E} |G_j|\le4Fm$ at every level. This reasoning does not require nested partitions. Apply (19) separately at each level. The groups are disjoint, so (16) gives

$$
\frac{\gamma m}{2}\le \sum_{j=0}^J \mathbb{E}\sum_{i\in G_j}\delta_i
 \le (J+1)\sqrt{100WFm}.
$$

It follows that $WF\ge\gamma^2m/(400(J+1)^2)$. Together the two estimates prove Theorem 8.

### Corollary 13 (Transfer by symmetry)

Consider a promise problem on labelings of $N\ge2$ positions invariant
under a doubly transitive permutation group. Suppose there is an encoding
of $m$ pairs of bits with fixed labels outside disjoint address sets,
one set of size at most $t$ for each input bit. Labels inside each set
depend only on its bit. Suppose that zero and one intersections give
opposite promised answers. Then (14) holds with these $t,m$.

**Proof.** Place the encoding by a uniform group element. Double transitivity gives
the same cross-pair collision probability, and invariance gives the same
average gap. The protocol and the two scale estimates use only these
properties and the ownership of the input bits. In particular, the result
applies to testing whether both parts of a code partition determine every
codeword whenever the code has the stated symmetry and encoding.

## 8. When only two rows can be used

This section proves (2) in the remaining range

$$
k\tau < H_\varepsilon,\qquad k\ge 2q+\lceil\log(256/\gamma)\rceil.
$$

There may be very few layers with an Alice row and a Bob row.
We average over these rare events, keeping the comparison with
tape-independent inputs. Use the word partition, random coloring including
auxiliary coins, and placement of Section 4.2. Put

$$
\eta=\gamma/32,\qquad W=(1+k\pi_A)(1+k\pi_B).
$$

In each regular layer use independent flags as in Section 4.3 with
$\rho_c=\eta\pi_c/(1+k\pi_c)$. In irregular layers take $\rho_A=\rho_B=0$.
Thus $\rho_c\le\min_w p_c(w)$, and in every regular layer

$$
W\rho_A\rho_B=\eta^2\pi_A\pi_B,\qquad
 k(\rho_A+\rho_B)\le2\eta.\tag{20}
$$

Keep a layer if it has exactly one flag of each exclusive kind, with all
others stars. Write $\mathcal H$ for the set of kept layers.
By (6) and (20),

$$
\mathbb{E} W\le(1+k\tau)^2,\qquad
 \mathbb{E}(W|\mathcal H|)\le M k(k-1)\eta^2\tau^2 .\tag{21}
$$

### 8.1. Two private rows

Give each kept layer one disjointness coordinate $(u,v)$.
Order the two flagged rows last, Alice's first among the two. Use $k-2$
public identity rows on the first $k-2$ columns, with zeros at the end.
The two remaining rows have independent uniform public prefixes of length
$k-2$. In the last two columns Alice chooses $(1,0)$ or $(1,1)$ according
as $u=0$ or $1$, and Bob chooses $(0,1)$ or $(1,1)$ according as $v=0$
or $1$. Multiply on the right by a fresh public uniform invertible matrix
and restore the slot order.

For any disjoint pair this gives the uniform full-rank law.
For $(1,1)$ it gives the uniform nullity-one law conditioned on the
unique nonzero left relation having a one in both specified positions.
Indeed the other entries of that relation are the sum of the two random
prefixes, and the right action is transitive at each fixed relation.
The remaining layers are generated publicly at full rank.
Use the flag-dependent padding rule everywhere.

Condition on the tape, placement, coloring and flags. For $T\in\mathcal H$
let $g_T$ be the signed acceptance gap (full minus defective) for the
disjointness laws of Lemma 12, averaging over the remaining
random choices. These choices can be implemented with public coins.
The conditional protocol has cost at most $C=rL(S+1)$. Lemma 12
and two applications of Cauchy–Schwarz give

$$
\mathbb{E}\left[W\sum_{T\in\mathcal H}g_T\right]
 \le \sqrt{25 C\,\mathbb{E} W\,\mathbb{E}(W|\mathcal H|)} .\tag{22}
$$

### 8.2. A lower bound on the weighted gap

Fix a layer $T$ and an ordered pair of distinct slots $(i,j)$.
Let $F_{ij}$ be the event that $i,j$ are its sole exclusive flags,
in order $A,B$. We claim

$$
\mathbb{E}\big[W\,\mathbf{1}_{F_{ij}}g_T\big]\ge
       \tfrac12\gamma\eta^2\tau^2 ,\tag{23}
$$

taking the summand zero off the event. The details below ensure that
conditioning on a rare event does not apply the stream guarantee to
a table chosen after seeing the tape.

For each $\sigma=0,1$ define a reference experiment independently of the
tape and coloring. At $\sigma=0$ use full matrices everywhere. At
$\sigma=1$ use the defective law just described for $T,i,j$, full elsewhere.
Write $Z_\sigma\in\{0,1\}$ for the actual algorithm's acceptance on the
resulting table with independent uniform padding and affine placement.
For the two placed slot addresses let $J_\sigma$ indicate classes $A,B$
in order. The reference guarantee gives
$\mathbb{E} Z_0-\mathbb{E} Z_1\ge\gamma$.

Let $a_\sigma$ denote the corresponding conditional acceptance probabilities
on $F_{ij}$, so $g_T=a_0-a_1$. For each sign we show

$$
\left|\mathbb{E}[W\mathbf{1}_{F_{ij}}a_\sigma]-\eta^2\mathbb{E}[J_\sigma Z_\sigma]\right|
 \le \eta^2(2\eta\tau^2+6\cdot2^{-k}).\tag{24}
$$

First require only the two specified flags and use the same two matrix
laws in $T$ regardless of additional flags. This is a comparison
experiment only. The additional mass is at most $2\eta^3\tau^2$ by a union
bound using (20) and (6). All other padding strings
now average to independent uniform strings, since full matrices in other
layers have the same law under every flag pattern. The specified two
strings are uniform conditional on the indicated classes.

For fixed unpadded rows $w_i,w_j$, tape, placement and coloring, the
comparison experiment therefore weights this conditional acceptance by
$\eta^2\mathbf{1}_{\mathrm{regular}}\pi_A\pi_B$. The reference expectation on
the right of (24) weights it by $\eta^2p_A(w_i)p_B(w_j)$.
On null conditioning events set the conditional value to zero.
Over $\phi$ the expected absolute difference of the weights, divided by
$\eta^2$, is at most

$$
\pi_A\pi_B\Pr[\text{irregular}]+
 \mathbb{E}|p_A(w_i)-\pi_A|+\mathbb{E}|p_B(w_j)-\pi_B|
 \le 4\cdot2^{-k}+2\cdot2^{-b/2}.
$$

Here we used (8), $\pi_A+\pi_B\le1$, and independence of the
unpadded rows from $\phi$ in the comparison. This proves (24).

In the reference experiment the two unplaced points coincide with
probability at most $2^{-b}$ by independent padding. Otherwise their
placed addresses have a common chunk with probability at most $2q^2/L$.
Averaging first over the coloring for the actual reference points gives

$$
0\le\tau^2\mathbb{E} Z_\sigma-\mathbb{E}[J_\sigma Z_\sigma]
       \le\tau^2(2^{-b}+2q^2/L).
$$

Thus the left side of (23), divided by $\eta^2\tau^2$, is at
least

$$
\gamma-4\eta-12\cdot 2^{-k}/\tau^2-2^{-b}-2q^2/L
 \ge\gamma/2 .
$$

Summing (23) over the $M k(k-1)$ choices and using
(22) and (21) gives
$C=\Omega_\varepsilon(M k^2\tau^2)$ since $k\tau<H_\varepsilon$.
This is the same estimate as (12).

### 8.3. Completion of Theorem 1

For $x=n/d\ge C_\varepsilon q$ with a sufficiently large constant, the choice
$k=\lfloor x/16\rfloor$ satisfies the lower threshold of this section.
Either (12) applies or the preceding two-row argument does.
Since $L=O_\varepsilon(q^2)$ and $Mk^2=\Omega(xB)$ by (13),
this gives (2). For $x<C_\varepsilon q$ and $n\ge2d+2$ use
(14) with $t=1$ and $m\ge B/2$, and multiply by $q$ to obtain
(3). For $n=2d+1$, (14) with $t=2$ proves
(4). Now $q=1,r=p$ gives (1) since $x\le3$ in the
central case. For fixed $d$ the lower bound with $p=1$ tends to infinity
and matches the deterministic upper bound.

## 9. Related work and open questions

#### Evaluation codes

Carlet [4, Chapter 9](note/references.bib) develops the algebraic immunity framework. Abbe, Shpilka and Ye [1](note/references.bib) survey Reed–Muller codes. Li et al. [12](note/references.bib) study constructions attaining optimal immunity. Our balanced construction uses a prescribed set of exchanges from the Hamming ball, with each of two parties controlling a disjoint pair of rows. Lemma 10 keeps the exact defect $|a\cap b|$ throughout that family, while Theorem 11 optimizes the number of triangular groups for the promise. Kashyap and Thangaraj [10](note/references.bib) analyze tree and trellis realizations of codes. Here each input labels coordinates of an already known code, and the algorithm decides whether each label class is a determining set.

#### Communication and order

Razborov [15](note/references.bib) established a distributional disjointness lower bound. The information argument in Section 6 follows the method of Bar-Yossef et al. [2](note/references.bib). Chakrabarti, Cormode and McGregor [6](note/references.bib) study robust communication bounds for randomly allocated inputs, including applications to random-order streams. Our order argument uses the doubly transitive affine action to place a fixed collection of disjoint address groups against an arbitrary schedule distribution. For a fixed placement we average the sum of squared acceptance gaps over chunk colorings. Grouping indices by their first conflict-free scale then improves the dependence on the advantage.

#### Rank and one-sided information

Clarkson and Woodruff [7, Theorem 5.4 in the full version](note/references.bib)
use indexing for a streaming rank bound. Sun and Wang [19](note/references.bib)
study distributed singularity. Li et al. [14](note/references.bib) and Sherstov and
Storozhenko [17](note/references.bib) give communication bounds for promised ranks.
Theorem 1.1 of [17](note/references.bib) includes nonconsecutive ranks for a single sum.
A communication bound for one block alone would not yield
Theorem 5. We give a binary rank witness following the
interpolation approach of [17, Section 3](note/references.bib). We use its small mass
outside the promise to control truncated transcript probabilities.
This proves an internal information bound on the full-rank distribution
alone. The direct sum then uses the standard one-sided information
argument [9, Lemma 15](note/references.bib). The relation of information and corruption
bounds for rectangular input distributions is studied in [5](note/references.bib).
Our two matrices are correlated when their sum is conditioned to be full.

#### Fixed matroids

For any known represented matroid on $N$ elements, two independent subsets
suffice to track whether both restrictions have full rank. Section 2.1
applies directly to binary matrices admitting efficient entry access.
Sun and Woodruff [20](note/references.bib) establish a tight
$\Omega(v\log v)$ connectivity bound on insertion streams of edges on $v$
vertices. Connectivity asks whether the given edge set spans a graphic
matroid. Here the stream labels the entire ground set in a preselected
order, and both classes must span.

#### Remaining questions

The triangular optimum of Theorem 11 is $\Theta(N/\sqrt n)$
at $n=2d+1$. It limits that construction only. Can a different encoding
close the gap to $O(N)$? For growing $d$ away from the center, can one
replace the factor $n/d$ in (1) by a larger factor matching the
compressed address bound? For repeated passes the product bound leaves
open whether a matching algorithm can trade passes for memory. For varying
orders, the exponential dependence on $q$ remains. In
Section 4.2 each row must be seen exclusively by one player,
which costs a factor $2^{-q}$ per owner. Finally, an adaptive algorithm
can make the cut and the schedule depend on previously observed labels.
Neither transfer addresses that setting.

#### Verification and availability

Lean 4 checks the kernels for both colors in Lemmas 9
and 10, their dimensions, balance in Lemma 10, the
threshold equivalence and the exact immunity in those constructions.
It also checks the local affine equations in Lemmas 6
and 14, equality of kernel dimensions in (10),
the two-row equations, triangular uniqueness and two finite averaging
steps. The full polynomial assembly for active layers, the triangular
optimum, the spectral and information bounds, probabilistic simulation,
algorithms and end-to-end streaming theorems are paper proofs.
Sources, tests and the verification map are available at
[khanukov/Streaming-Space-Lower-Bounds](https://github.com/khanukov/Streaming-Space-Lower-Bounds).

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

### Lemma 14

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

### Corollary 15 (A separating order)

If all $s=0$ addresses precede all $s=1$ addresses, one pass requires
$S\ge(1-H_2(\varepsilon))Mk^2$ bits. Here $H_2$ denotes binary entropy.

**Proof.** Choose independent uniform matrices and query $u=e_i$. The first part
depends only on the $Mk^2$ bits of data. Given the midpoint state and the
random tape, one can predict any one of them by choosing the appropriate
suffix. Each conditional bit entropy is at most $H_2(\varepsilon)$, since the
error bit and the prediction determine the true bit. Subadditivity and
the state bound give the claim, the usual indexing argument [11](note/references.bib).

### A.1. A general input-independent order

A separating cut is unavailable for a general order. The following
estimate quantifies the cost of predicting a parity without knowing
the query at the cut.

### Lemma 16 (Predicting a parity)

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

### Theorem 17 (Finite one-pass bound)

Let $\gamma=1-2\varepsilon>0$. In the parameters of Section A, take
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
From $R,D,Z$ and $u$ finish the suffix on the queried table and use its acceptance bit to predict the parity in Lemma 14.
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
extra randomness. Lemma 16, followed by subadditivity, gives

$$
H(X\mid B)\le Mk+k\sum_T\mathbb{E} e_T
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
$\theta=\lfloor\gamma N/8\rfloor/N$ in Theorem 17.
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

### Proposition 18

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

Give Alice a uniform $k$-bit vector $A$ and Bob a singleton at index $j$. The output reveals $A_j$ up to complementation, and the promise always holds. Alice sends the midpoint state $M$. For public randomness $R$, including any private coins exposed for this simulation, the binary prediction error implies $H(A_j\mid M,R)\le H_2(\varepsilon)$ for each fixed $j$. Indeed the prediction and its error bit determine $A_j$. Hence the standard one-way indexing argument [11](note/references.bib) gives

$$
S\ge I(A;M\mid R)=k-H(A\mid M,R)\ge k(1-H_2(\varepsilon)).
$$

This proof permits the placement to depend on the fixed order. For a distribution over orders, correctness on each fixed table only controls the average error across orders. Choosing the placement after seeing the sampled order could violate that guarantee.

## References

See the [numbered list](note/Streaming-AI-short.pdf#page=22) and [BibTeX database](note/references.bib).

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
The author is responsible for the mathematical claims, attribution and
presentation.
