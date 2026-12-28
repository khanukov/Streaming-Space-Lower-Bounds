# Streaming Space for Spanning Partitions of Reed-Muller and Grassmann Codes

**Dmitry Khanukov** · Revision 8 · 28 December 2026

[Typeset article](note/Streaming-AI-short.pdf) · [Source](note/Streaming-AI-short.tex) · [Formalization map](VERIFICATION.md)

## Abstract

<!-- tex-sha256 2d192e7a7489a92681442b20d60cc362554121ba7bf278d028c610f11b6410ec -->

A known linear code has its coordinates labeled with two colors.
How much memory is needed to decide whether each color determines
every codeword? We allow the algorithm to choose any distribution on
permutations independently of the labels and to repeat the sampled
permutation for $p$ passes. For generalized Reed–Muller codes of
degree $d$ in $n$ variables and Grassmann codes on $d$-subspaces of
an $n$-dimensional space over a field of order $Q$, we prove
$p(S+1)=\Omega(\gamma^2(n/d)D\log Q)$. Here $S$ is the space in bits,
$D$ is the code dimension and $\gamma=1-2\varepsilon$ for worst-case
error $\varepsilon<1/2$. It suffices that $n/d\ge16\lceil64\ln(12/\gamma)\rceil$.
The bound holds even when
one color has exactly $D$ coordinates and the other is guaranteed to span.
For fixed $d$ this gives the tight one-pass bound
$\Theta_{d,\varepsilon}(n^{d+1}\log Q)$ uniformly in $Q$.
For binary Reed–Muller codes we also prove
$p(S+1)=\Omega_\varepsilon((n/d)\binom{n}{d})$ throughout $1\le d<n/2$.
The proof encodes matrix rows in addresses while keeping the input
distribution independent of the read order. It uses a communication
bound for detecting one low-rank sum in a list of matrix pairs.

## 1. Introduction

Suppose the positions of a codeword are split between two storage
devices. Could either device alone recover the entire word? The answer
depends only on the split. Even if the code is known and the split
arrives one bit at a time, certifying recoverability can take as much
memory as keeping a basis of positions.

Write a generator matrix with its coordinates as rows, so that
a message $z\in\mathbb F_Q^D$ produces the word $(r_x z)_{x\in\mathcal P}$.
Here $Q$ is a prime power, $D$ is the dimension and $N=|\mathcal P|$.
For $U\subseteq\mathcal P$ write $\nu(U)=D-\operatorname{rank}(r_x:x\in U)$.
A set spans if $\nu(U)=0$, or equivalently if restriction to it is
injective on codewords. A spanning set of size $D$ is an
*information set*. We ask whether $\nu(U)=\nu(U^c)=0$.

#### Access and error

An algorithm samples its entire random tape, including a permutation of
$\mathcal P$, independently of the labels. In each of $p\ge1$ passes it
reads the membership bits of $U$ in that same order. The tape, code,
schedule and position in the stream are free. Between observations
there are at most $2^S$ states, including persistent halting states.
All retained input information must be in the state. Computation between
observations is unrestricted. Error is at most $0\le\varepsilon<1/2$ on each
promised labeling, averaged over the tape. This includes fixed orders
and uniformly random orders. Write $\gamma=1-2\varepsilon$ for the advantage.
Logs are base two unless marked $\ln$.

### 1.1. Results

For generalized Reed–Muller codes the addresses are points of
$\mathbb F_Q^n$. The row lists the values of all monomials of total
degree at most $d$ and individual degrees below $Q$ [16, 1](note/references.bib).
Their number is $D=K_Q(n,d)$. For Grassmann codes an address is a
$d$-space in $\mathbb F_Q^n$ and its row is the exterior product of
a basis, in the standard basis of $\bigwedge^d\mathbb F_Q^n$ [13](note/references.bib).
A change of basis rescales the row. Coordinate spaces give every
standard row, so $D=\binom{n}{d}$.

### Theorem 1 (Testing an information set)

In either family let $d\ge1$ and
$n/d\ge C_\varepsilon=16\lceil64\ln(12/\gamma)\rceil$. Fix any integer
$1\le\delta\le\lfloor n/(2048d)\rfloor$. Even on the promise

$$
|U|=D,\qquad (\nu(U),\nu(U^c))\in\{(0,0),(\delta,0)\},
$$

deciding whether $U$ is an information set requires

$$
p(S+1)=\Omega\big(\gamma^2(n/d)D\log Q\big).\tag{1}
$$

The implicit constant is absolute. For fixed $d$ and $\varepsilon$ the one-pass space is $\Theta_{d,\varepsilon}(n^{d+1}\log Q)$
bits as $n$ grows, uniformly in $Q$. The upper bound is deterministic,
takes polynomial time in $n,D,\log Q$ per observation and also tests
both colors without a promise.

For instance, at $d=2$ each one-pass test takes order $n^3\log Q$ bits.
The Grassmann input has one bit per plane, the affine input one
bit per point. The number of positions varies greatly between them.
The cost in both cases is the order of the space for $D$ addresses.

### Theorem 2 (All binary degrees below half)

For binary Reed–Muller codes and $1\le d<n/2$, let
$K=K_2(n,d)=\sum_{j=0}^d\binom nj$. With $|U|=K$, distinguishing
$(0,0)$ from $(1,0)$ if $n\ge2d+2$, or from $(1,1)$ if $n=2d+1$,
requires

$$
p(S+1)=\Omega_\varepsilon\left(\frac nd\binom{n}{d}\right).
$$

A deterministic one-pass algorithm uses $O(K\log(e2^n/K))$ bits.

At $n=2d+1$ this leaves a factor of order $\sqrt n$ for one pass.
The lower bounds hold for testing $U$ alone as well. In binary terms,
if $f$ has zero set $U$, a polynomial annihilating $f$ or $1+f$
vanishes on a color. Thus testing whether the algebraic immunity
of $f$ exceeds $d$ [6, Chapter 9](note/references.bib) is exactly the two-color
problem. On the negative promise of Theorem 2 it equals $d$.
Indeed, a nonzero polynomial of smaller degree in a one-dimensional
kernel could be multiplied by a coordinate nonconstant on its support,
giving a second independent polynomial of degree at most $d$.
Such a coordinate exists since a singleton indicator has degree $n$.

### 1.2. What the proof needs

The two obstacles are the single output bit and the order chosen by
the algorithm. We separate them. First consider two players who each
hold a list of matrices. Communication counts all transmitted bits,
including the final answer, with independent public randomness available.

### Theorem 3 (Detecting one low-rank sum)

Alice and Bob each hold $M\ge1$ matrices of order $\ell$ over
$\mathbb F_Q$. For $0\le m<R\le\ell$, distinguish all corresponding
sums having rank $R$ from exactly one having rank $m$ and all others
rank $R$. Except when $Q=2$ and $\ell=1$, the worst-case randomized
communication complexity for fixed $0<\varepsilon<1/2$ is

$$
\Theta_\varepsilon\big(M(1+m^2\log Q)\big).
$$

Outside that exception the lower bound is $\Omega((1-2\varepsilon)^2 M(1+m^2\log Q))$ including at
zero error. The upper bound for positive error is
$O((M+\log(1/\varepsilon))(1+m^2\log Q))$. In the exceptional case parity
of all sums suffices in constant communication.

For a single sum, Sherstov and Storozhenko [21](note/references.bib) already determine
the complexity for arbitrary rank gaps. Multiplying that lower bound by
$M$ would presume we need $M$ answers. Instead, we show that a protocol
capable of detecting one exceptional block pays information even on the
distribution where every block is full. The key is to clip the two likelihood factors of each accepting
transcript. The rank estimate bounds acceptance after clipping. A
successful protocol must therefore give large mass to transcripts
where a factor was clipped, which forces high information on full
inputs. The one-sided embedding of [14, Lemma 15](note/references.bib) can then
charge this cost to every block.

#### From matrix entries to membership bits

A row $w$ is stored by selecting one address $x(i,w,v)$ for its slot
$i$. A random auxiliary parameter $v$ gives many equivalent choices.
The players would like to process the two halves of the permutation
separately and exchange only the state. Forcing the address for Alice's
row into the first half can bias the table towards the sampled order.
In that case a guarantee for each fixed input need not apply.

Section 2 shows how to choose the private slots before seeing
their rows and compensate for that bias with public slots. It proves
the transfer using Theorem 3. Section 3 constructs
the addresses for both codes. A triangular ordering of the Grassmann
layers supplies extra randomness even when $d$ is large.
Section 4 gives the matching algorithm for fixed $d$.
Section 5 completes the binary range using only four points
per pair of bits. Section 6 proves Theorem 3 independently
of the streaming arguments.

## 2. How to simulate a pass without biasing the input

A layer $T$ holds a $k$-by-$k$ matrix over $\mathbb F_Q$. Slot $i$ in
the layer stores row $w$ by selecting the address $x(T,i,w,v)$, where
$v$ ranges over a finite nonempty set of padding choices. Call these
choices for fixed $T,i,w$ a *fiber*. An encoding of $M$ layers
consists of fixed public addresses and one selected address per slot.
Let $\phi$ be a random permutation of the $N\ge8$ addresses preserving
the promise and answer. For a fixed class $A$ of density $\pi$, put

$$
P_\phi(T,i,w;A)=\Pr_v[\phi(x(T,i,w,v))\in A],
$$

where $v$ is uniform on its fiber.

### Lemma 4 (Transfer by concentration on each fiber)

Assume that every choice of padding gives the same promised answer
on all invertible layers, and the opposite promised answer whenever
exactly one layer has nullity $\delta$ and the others are invertible.
Assume for every $T,i,w,A$ that

$$
\mathbb{E}_\phi P_\phi=\pi,\qquad \mathrm{Var}_\phi P_\phi\le4\pi Q^{-2k}.\tag{2}
$$

For $k\ge k_0(\varepsilon)=\lceil64\ln(12/\gamma)\rceil$ and
$1\le\delta\le\lfloor k/128\rfloor$, we have
$p(S+1)=\Omega(\gamma^2Mk^2\log Q)$ with an absolute constant.

**Proof.** Fix an input to Theorem 3 with $M$ pairs of order
$\ell=\lfloor k/16\rfloor$ and sum ranks $\ell$ or $\ell-\delta$.
Use public coins to draw the entire algorithm tape and independently
$\phi$. Alice will process the first $\lfloor N/2\rfloor$ addresses
of the order and Bob the rest. Write $A_c$ for player $c$'s half and
$\pi_c$ for its density, at least $1/3$.

#### Reference distribution

Independently of the tape and $\phi$, draw uniform invertible layer
matrices except at the exceptional index, if present, where the matrix
is uniform of nullity $\delta$. Draw all paddings independently and
uniformly, then apply $\phi$. The algorithm's average error on this
input is at most $\varepsilon$. We will compare the *joint* law of the
tape and encoded set with this reference law.

#### Step 1. Assign slots before drawing rows

Condition on the tape. Call a layer regular if for both players
$p_c=P_\phi(T,i,w;A_c)\ge\pi_c/2$ for every $i,w$. By (2)
and Chebyshev's inequality, the probability that a specified layer
is irregular is at most

$$
16 k Q^{-k}(1/\pi_A+1/\pi_B)\le96 k Q^{-k}.
$$

This union bound is over $kQ^k$ possible slot and row pairs in one
layer. Thus regularity can be checked without knowing any input row.
Use public coins in regular layers to flag slots independently for Alice or Bob with
probability $1/8$ each, leaving it unflagged with probability $3/4$.
Leave every irregular layer unflagged. In a regular layer the number
of flags of each kind has mean $k/8$. The probability that either
kind has fewer than $\ell$ flags is at most $2\exp(-k/64)$ by the
multiplicative Chernoff bound.

#### Step 2. Fill the slots

If a layer lacks enough flags, draw its entire matrix uniformly from
the invertible matrices using public coins. Otherwise select the first
$\ell$ slots of each kind. Order the unselected slots first, followed
by Alice's and Bob's selected slots, undoing this order after filling
the matrix. Write $h=k-2\ell$. For the input pair $A,B$ in this layer
publicly draw fresh independent uniform invertible matrices $G_A,G_B$ of order
$\ell$ and $G_0$ of order $k$, and uniform independent $\ell$-by-$h$
matrices $C,E$ independent of them. Set

$$
Z=\begin{pmatrix}
 I_h&0&0\\
 C&G_A&G_A A\\
 E&G_B&-G_B B
 \end{pmatrix}G_0 .\tag{3}
$$

The underlying row split is the reduction of Li et al. [17, proof of
Theorem 29 in the preprint](note/references.bib). Here we randomize the split to
control the conditional law for every successful assignment of slots.
Only the middle rows require Alice's input and only the last rows
require Bob's.

Before multiplication by $G_0$ the right kernel consists of columns
$(0,-Ay,y)$ with $(A+B)y=0$. For $Z$ it is the image of this kernel
under $G_0^{-1}$. If $A+B$ is invertible, $Z$ is uniform invertible
because of $G_0$. This law is identical to that of the fallback.

If $W$ is the $\delta$-dimensional left kernel of $A+B$, the left
relations in the displayed row order are precisely

$$
(-uG_A^{-1}C+uG_B^{-1}E,\ uG_A^{-1},\ -uG_B^{-1})\qquad(u\in W).
$$

The maps into the last two blocks are independent uniform injections,
by extension of bases. Given them, the first component is a uniform
linear map to $\mathbb F_Q^h$ since $C$ is uniform. Each $\delta$-space
projecting injectively to both selected blocks has
$|\mathrm{GL}_\delta(\mathbb F_Q)|$ parametrizations by $W$. Thus the left
kernel is uniform among such spaces.

Right multiplication is transitive on matrices with a fixed left
kernel. Indeed $uZ_1\mapsto uZ_2$ is an isomorphism of their row spaces
and extends to the ambient space. Hence $G_0$ makes the matrix uniform
conditional on the kernel. For an unrestricted uniform matrix of
nullity $\delta$ the left kernel is uniform by left multiplication.
Its probability of failing either projection condition is at most

$$
2(Q^\delta-1)\frac{Q^{k-\ell}-1}{Q^k-1}\le2Q^{\delta-\ell},
$$

by counting nonzero vectors with a vanishing projection. This bounds
the total variation cost of imposing both conditions. Undoing the slot
permutation preserves the bound.

#### Step 3. Restore uniform padding

In a regular layer, given a row value, let $u(v)$ be uniform mass on
its fiber and $u_c(v)$ the conditional mass given placement in $A_c$.
A slot flagged for $c$ uses $u_c$, even if it was not selected.
An unflagged slot uses

$$
\frac{u(v)-u_A(v)/8-u_B(v)/8}{3/4}.\tag{4}
$$

This is a probability law because the halves are disjoint and
$p_c\ge1/6$. In irregular layers use $u$. Use independent public coins for public slots and fresh private coins
for selected slots. A player can sample a selected address using its
own row. The other addresses are public.

#### Step 4. Compare the two experiments

Augment the reference experiment with the same flags. Draw its layer
matrices independently of the flags, then use Step 3 conditional on
those matrices. Given the tape, placement and matrices, averaging over
each flag recovers $u$ exactly by (4). The independent
flags recover the product law even though the selection of private
slots in Step 2 depends on multiple flags.

Now condition on the tape, placement and all flags in both experiments.
Every full layer agrees exactly, including on fallback. The layers use
independent coins under this conditioning. For the one possible
exceptional layer charge distance one on fallback and at most
$2Q^{\delta-\ell}$ otherwise. The same conditional padding rule cannot
increase distance. Averaging gives a total error increase at most

$$
96kQ^{-k}+2\exp(-k/64)+2Q^{\delta-\ell}.
$$

There is no factor $M$. Put $u=\exp(-k/64)\le\gamma/12$.
Since $k\ge k_0(\varepsilon)\ge128$, we have $96k\le2^{k/2}$ and
$\ell-\delta\ge7k/128-1\ge3k/64$. Hence $96kQ^{-k}$ and
$Q^{\delta-\ell}$ are each at most $u^2$ for all $Q\ge2$.
The total increase is at most $2u+3u^2\le3u\le\gamma/4$.

Each player can evaluate membership in its half from the public
addresses and its own selections. Exchanging the state at boundaries
and announcing the answer costs at most $2p(S+1)$ bits. Theorem 3
applies at advantage at least $\gamma/2$, with $\ell-\delta=\Omega(k)$.
This proves the lemma.

## 3. Two encodings of private rows

We prove the lower bound of Theorem 1. Put
$k=\lfloor n/(16d)\rfloor$ and take $C_\varepsilon=16k_0(\varepsilon)$.
Both encodings start with an information set and replace $k$ of its
rows in each of $M$ layers. The replacements must do two jobs.
Their projections onto the removed coordinates must record rank,
and they must be sufficiently dispersed under random placement.
Split the $n$ coordinates into four groups of dimensions

$$
a=n-5k-1,\quad k,\quad k+1,\quad b=3k
$$

called the first, data, marker and padding groups, respectively.
Since $n\ge16dk$ and $k\ge1$, we have $a\ge 2d+1$.
Write $s_0,\ldots,s_k$ for the marker basis and $u_1,\ldots,u_k$ for
the data basis. A marker $s_0+s_i$ identifies slot $i$ even when
its row $w$ is zero. We identify $w$ with $\sum_j w_j u_j$.

### 3.1. Affine evaluations

At $d=1$ the standard information set is the origin and all unit
points. Keep the origin and every unit point except those in the
data group. An affine function vanishing there can depend only on
the data coordinates. Its values on the $k$ replacements are the
matrix applied to the vector of remaining coefficients. Higher degrees
give many copies of this test.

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
Indeed each indicator has mean $\pi$, and distinct indicators have
nonpositive covariance by sampling without replacement.

### 3.2. Grassmann evaluations

Write $B_d=\binom{n}{d}$. If we vary only the last vector of a basis,
two choices still share a $(d-1)$-space. Varying every vector in a
common $b$-dimensional padding space also fails when $d>b$.
We obtain extra freedom by allowing a change in one layer to affect
later columns of the projected matrix.

#### Choosing the layers

Use the $(d-1)$-sets $T=\{t_1<\cdots<t_{d-1}\}\subseteq[a]$ for which
every suffix of $[a]$ has at least twice as many nonmembers as members.
At least half the sets qualify. Indeed a violation with $r$ members
puts at least $r$ elements in the last $3r-1$ positions. For a uniform
set the probability of any violation is at most

$$
\sum_{r=1}^{d-1}\binom{3r-1}{r}\left(\frac{d-1}{a}\right)^r
 \le\sum_{r\ge1}\left(\frac{8}{10k}\right)^r<\frac12,
$$

since $a\ge10dk$ and $k\ge128$. For $h<d$ let $E_h$ be the span of the first-group
vectors $e_j$ with $j>t_h$ and $j\notin T$. Put $E_d=0$.
These spaces are nested, with $\dim E_h\ge2(d-h)$ by the suffix
starting at $t_h$.

#### Triangularity

Include all coordinate $d$-spaces except the $Mk$ given by one
chosen $T$ and one data vector $u_j$. In slot $i$ of $T$ take the
span of the following vectors, with $z_h\in E_h$ and $v_h$ in the
padding group, all choices free.

$$
e_{t_1}+z_1+v_1,\ \ldots,\ e_{t_{d-1}}+z_{d-1}+v_{d-1},
 \quad s_0+s_i+w+v_d .
$$

The projection to the first group has pivot set $T$. Its kernel on
the chosen space is a line whose generator with $s_0$ coefficient one recovers
$i,w$. The two marker entries exclude coordinate spaces. Thus the
selected set has exactly $B_d$ distinct addresses.

Modulo the included coordinate wedges, surviving terms must use
$w$ from the last vector and first-group coordinates from all others.
Each replacement of $e_{t_h}$ by a term in $z_h$ increases that index.
After sorting, a surviving term belongs either to the original $T$,
with coefficients $w_j$, or to a lexicographically later layer.
The projected square matrix is block upper triangular with exactly the
prescribed diagonal blocks. If they are all invertible the matrix is
invertible. With one exceptional block, back substitution forces later
variables to zero and determines earlier variables uniquely from a
kernel vector of that block. This is where the single-exception promise
is used.

#### The other color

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
Draw the padding in a fixed fiber twice independently, including the
$z_h$. The two spaces are graphs over the same $d$-space spanned by
the unpadded vectors. They intersect nontrivially precisely when the
difference of the two maps has a kernel of positive dimension.
Its images of the basis vectors are independent, the $h$th uniform in
$E_h$ plus the padding group. Reveal them in reverse order. The previous
$d-h$ images lie in this space by nesting. The probability of any
linear dependence is thus at most

$$
\sum_{h=1}^d Q^{d-h-b-\dim E_h}
 \le Q^{-b}\sum_{r\ge0} Q^{-r}\le2Q^{-b}\le Q^{-2k}.
$$

Two independent uniform $d$-spaces in the entire ground set intersect
nontrivially with probability $\eta\le (Q^d-1)^2/(Q^n-1)\le 2Q^{-2k}$, by counting common nonzero vectors. Given zero intersection,
the placed pair has the law of the uniform pair with the same condition.
Given a nontrivial intersection the first placed space is still uniform.
For any fixed class of density $\pi$ this gives

$$
\mathbb{E}_\phi P_\phi^2\le\frac{\pi^2}{1-\eta}+\pi Q^{-2k}.
$$

Since $\eta/(1-\eta)\le 3Q^{-2k}$ here, Lemma 4 applies.

### 3.3. Counting layers and completing the lower bound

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
A_{d-1}(a)\ge
 \left(1-\frac{(5k+1)(d-1)}{n}\right)A_{d-1}(n)
 \ge \frac12 A_{d-1}(n).
$$

Thus $M\ge A_{d-1}(n)/4$ in both families. The upper ratio bound
gives $A_{d-1}(n)\ge dD/(2(n+d-1))$. Since $k\ge n/(32d)$,
$Mk^2=\Omega((n/d)D)$. The defect limit in Lemma 4 is
$\lfloor k/128\rfloor=\lfloor n/(2048d)\rfloor$. This proves
(1). The ratio bounds also give $D=\Theta_d(n^d)$ for fixed
$d$, uniformly in $Q$.

## 4. A deterministic basis algorithm

Store independent addresses for each color. To perform an update in
small space, keep the addresses sorted and store a bit mask of pivot
columns. If there are $j$ stored rows, write $R$ for their $j$-by-$D$
matrix and $J$ for the sorted pivot indices. Maintain $H=R_{:,J}$
invertible. Entries are queried from addresses as needed.

Given a row $z$, compute $y=z_J H^{-1}$ and scan $z-yR$ for a nonzero
entry. If none exists, discard the row. Otherwise append its address
and the corresponding pivot column, then sort both lists. The Schur
complement at the new entry proves invertibility before sorting, and
permutations preserve it. For $j=0$ the residual is $z$. At the end
each list length is its color's rank.

#### Computing the residual

For $j>0$ compute $P_H(t)=\det(I-tH)=\sum_{i=0}^j c_i t^i$ by the
Berkowitz recurrence [3, 22](note/references.bib). For each leading block $L$ of
order $h$, bordered by a column $v$, a row $w$ and scalar $a$ to
form $L'$, use

$$
P_{L'}(t)=P_L(t)\left(1-ta-t^2\sum_{i=0}^{h-1}t^i wL^iv\right)
 \pmod {t^{h+2}}.\tag{5}
$$

Start with $1$ for the empty block. This is the Schur complement
over formal series, using $(I-tL)^{-1}=\sum_{i\ge0}t^i L^i$ even for
singular $L$. Iterating one row vector and retaining coefficient
arrays takes $O(D)$ field elements and $O(D^4)$ operations and entry
queries over all borders. Since $c_j\ne0$, Cayley–Hamilton gives

$$
y=-c_j^{-1}\sum_{i=0}^{j-1}c_i z_J H^{j-1-i}.
$$

Horner evaluation costs $O(D^3)$ more operations and queries.
Thus one polynomial computation suffices for all candidate pivots.

#### Space

Store each point in $n$ field elements or each subspace as a basis in
$dn$ elements. A queried entry is a monomial or a minor of order $d$,
computable in polynomial time with $O(n+d^2)$ extra field elements.
Monomials and minors can be enumerated in polynomial time per column.
The total is $O(dnD\log Q)$ bits, proving the upper bound in
Theorem 1. We use a standard field representation with
polynomial-time arithmetic in $\log Q$.

For binary evaluations use a $K$-bit pivot mask. Encode sorted addresses
by positive gaps starting at $-1$ in the universe $0,\ldots,N-1$.
A gap $g$ needs $1+2\lfloor\log g\rfloor$ bits by prefixing its binary
expansion with one zero per bit after the leading bit. The gaps sum
to at most $N$. Concavity gives at most $j+2j\log(N/j)$ bits for a
nonempty list. This is $O(K\log(eN/K))$ since $j\le K$.
Decode by scanning, rewriting through a second buffer. Monomial queries
and all counters use $O(n+K)$ bits here. Since $K\ge n+1$ this proves
the upper bound in Theorem 2.

## 5. Binary codes up to the middle degree

If $n/d\ge C_\varepsilon$, Theorem 1 with $Q=2$ and $\delta=1$
proves the lower bound in Theorem 2 since $K\ge\binom{n}{d}$.
When $n/d<C_\varepsilon$ it suffices to obtain $\Omega_\varepsilon(\binom{n}{d})$.
We do this by encoding disjointness with exactly $K$ selected points.

### 5.1. Four points per pair of bits

Identify binary points with subsets. Reserve one coordinate $z$.
Pair the remaining $n-1$ coordinates consecutively as $(u_j,v_j)$,
allowing a final unpaired coordinate. For each pair and each
$(d-1)$-set $T$ strictly after that pair, form a group indexed by $i$ with

$$
P_i=T\cup\{u_j\},\quad R_i=T\cup\{v_j\},\quad
 V_i=P_i\cup\{z\},\quad W_i=P_i\cup\{v_j\}.
$$

The groups are disjoint. The first occupied pair determines $j$,
and the remaining ordinary coordinates determine $T$.
The number of groups satisfies

$$
m=\sum_{j=1}^{\lfloor(n-1)/2\rfloor}\binom{n-1-2j}{d-1}
 \ge\frac12\binom{n-2}{d}\ge\frac18\binom{n}{d} .
$$

Indeed we take alternate terms, starting with the largest, of the
sum of $\binom{t}{d-1}$ for $0\le t\le n-3$. The last inequality
uses $n\ge2d+1$.

Start with the radius-$d$ ball. Remove all $P_i,R_i$. Alice puts
back $P_i$ if $a_i=1$ and $R_i$ otherwise. Bob inserts $V_i$ if
$b_i=1$ and $W_i$ otherwise. Each group contributes two points, so
$|U|=K$. Let $h=\sum_i a_i b_i$ over the integers.

A multilinear polynomial of degree at most $d$ vanishing on all
unchanged points has zero coefficients except possibly those at
$P_i,R_i$, by increasing set size. Denote these coefficients by
$\xi_i,\eta_i$. Of all reserved low points only $P_i$ lies in $V_i$,
since it is the only $d$-subset avoiding $z$. In $W_i$ the only ones
are $P_i,R_i$, since deleting a member of $T$ leaves the first
occupied pair doubly occupied. The equations therefore separate.

| $a_i$ | $b_i$ | Selected rows | Evaluations forced to zero | Free coefficient |
| --- | --- | --- | --- | --- |
| 0 | 0 | $R_i,W_i$ | $\eta_i,\ \xi_i+\eta_i$ | none |
| 0 | 1 | $R_i,V_i$ | $\eta_i,\ \xi_i$ | none |
| 1 | 0 | $P_i,W_i$ | $\xi_i,\ \xi_i+\eta_i$ | none |
| 1 | 1 | $P_i,V_i$ | $\xi_i,\ \xi_i$ | $\eta_i$ |

Thus $\nu(U)=h$. If $n\ge2d+2$, the complement contains all points
of weight at least $n-d\ge d+2$. Flipping every bit sends them to
the radius-$d$ ball and preserves degree, so $\nu(U^c)=0$.

If $n=2d+1$, flipping the complement starts from a radius-$d$ ball
with the same pattern of exchanges. With a star denoting the flip,
relabel each group as

$$
(P'_i,R'_i,V'_i,W'_i)=(W_i^*,V_i^*,R_i^*,P_i^*).
$$

Inclusion reverses, so the incidence pattern is unchanged. The
unselected high point becomes $P'_i$ if $b_i=1$ and $R'_i$ otherwise.
The unselected low point becomes $V'_i$ if $a_i=1$ and $W'_i$
otherwise. Thus the table applies with the parties exchanged and
$\nu(U^c)=h$. We will only use $h=0,1$.

### 5.2. An information bound for disjointness

We need an estimate that survives averaging over orders. We give
the cut-and-paste argument of Bar-Yossef et al. [2, Lemma 6.3](note/references.bib)
in the form used here. Under $\mu_0$ all pairs $(a_i,b_i)$ are
independent. Independent fair bits $J_i,Z_i$ determine pair $i$.
Selector $J_i$ chooses which party gets $Z_i$, with the other bit zero.
Under $\mu_i$, replace pair $i$ by $(1,1)$ and leave the others
independent with their original laws. Write $\Delta_i$ for the absolute
difference of acceptance probabilities under $\mu_i$ and $\mu_0$.

### Lemma 5

For any deterministic two-party protocol with transcript length at most $C$ bits, including the output bit, $\sum_{i=1}^m\Delta_i^2\le 25\ln(2)C\le25C$. The same bound holds with independent public randomness.

**Proof.** Use $\mathcal{H}(P,Q)^2=1-\sum_t\sqrt{P(t)Q(t)}$ for Hellinger distance. It is Euclidean distance between square roots divided by $\sqrt2$. Cauchy–Schwarz gives $\mathrm{TV}\le\sqrt2 \mathcal{H}$. For equiprobable laws $P,Q$ of a transcript conditioned on a fair bit $Z$, let $\bar P=(P+Q)/2$. Jensen's inequality for $-\ln$ yields
$D_{\mathrm{KL}}^{\mathrm{nat}}(P\Vert \bar P)\ge-2\ln\sum_t\sqrt{P(t)\bar P(t)}\ge2\mathcal{H}^2(P,\bar P)$.
The triangle inequality via $\bar P$ now gives $\mathcal{H}^2(P,Q)\le 2\ln(2) I(Z;\text{transcript})$, with information in bits.

Fix $i$ and $J_{-i}$. Let $P_{uv}$ be the transcript law with pair $i$ fixed to $(u,v)$. The remaining inputs of the two parties are independent under this conditioning. Each transcript has a rectangular preimage, since each successive message restricts just one side for a fixed history. Hence pointwise $P_{00}P_{11}=P_{01}P_{10}$. Writing $\alpha=\mathcal{H}(P_{00},P_{10})$ and $\beta=\mathcal{H}(P_{00},P_{01})$ gives

$$
\mathcal{H}(P_{00},P_{11})=\mathcal{H}(P_{01},P_{10})\le\alpha+\beta.
$$

Under $\mu_0$ the conditional law is $\bar P_0=P_{00}/2+(P_{10}+P_{01})/4$. Inserting $P_{00}$ between this mixture and $P_{11}$ gives

$$
\mathrm{TV}(\bar P_0,P_{11})\le \tfrac14\sqrt2(\alpha+\beta)+\sqrt2(\alpha+\beta)
 =\tfrac{5\sqrt2}4(\alpha+\beta).
$$

Averaging over $J_{-i}$ and squaring gives $\Delta_i^2\le(25/4)\mathbb{E}(\alpha^2+\beta^2)$. The fair-bit inequality for the two choices of $J_i$ gives $\mathbb{E}(\alpha^2+\beta^2)\le4\ln(2) I(Z_i;\Pi\mid J)$ for transcript $\Pi$ under $\mu_0$.

The $Z_i$ are independent given $J$. Thus $\sum_i I(Z_i;\Pi\mid J)\le I(Z;\Pi\mid J)\le C$ by conditional subadditivity and padding to fixed length. For public randomness condition on the coins and use Jensen's inequality.

### 5.3. Separating the addresses

Invertible affine substitutions preserve the space of degree at most $d$
in both directions, and hence preserve both nullities. Independently of
the tape, apply a uniform
invertible affine permutation to the construction. Fix the tape and
placement, and let $\Delta_i$ now be the corresponding gaps for the
algorithm. Since the placement preserves each promised answer and
the inputs in both laws are independent of the tape,
$\mathbb{E}\Delta_i\ge\gamma$.

Partition the permutation into $L=\lceil16/\gamma\rceil$ consecutive
chunks of sizes differing by at most one, allowing empty chunks.
Call a group good if no Alice point lies in the same chunk as a Bob
point of that group. Given the tape, each cross pair has uniform
distinct images by double transitivity. Its collision probability
is at most $(\lceil N/L\rceil-1)/(N-1)\le1/L$. A union bound over
four pairs gives
$\mathbb{E}[\mathbf{1}_{i\ {\mathrm{good}}}\Delta_i]\ge\gamma-4/L$.

Assign chunks independently to the players by fair coins, using the
same assignment on each pass. Retain the groups whose four points
are assigned to their respective owners. For a fixed tape and
placement every good group is retained with probability at least
$1/16$. Fix the assignment and denote the retained set by $H$.
Publicly draw pairs outside $H$ from their independent $\mu_0$
marginals. The players simulate each chunk using just their retained
bits and public data, with cost at most $pL(S+1)$ including the output.
For $i\in H$ the gap under the two laws on retained pairs is exactly
$\Delta_i$, since all discarded pairs have the same independent law
in both cases. Lemma 5 yields

$$
\sum_{i\in H}\Delta_i^2\le25pL(S+1).
$$

Averaging over assignments gives the same bound times $16$ for
the sum over good groups. Hence by Cauchy–Schwarz

$$
m^2(\gamma-4/L)^2\le
 m\,\mathbb{E}\sum_{i\ {\mathrm{good}}}\Delta_i^2\le400mpL(S+1).
$$

This completes the proof of Theorem 2.

## 6. Why every full block costs information

It remains to prove Theorem 3. The rank laws here are
separate from the bit laws in Section 5.2. We first
give an estimate for a single sum and then embed it into a list.

### 6.1. A signed estimate for rank

Let $G=\mathbb F_Q^{\ell\times\ell}$, with uniform law $U_G$. Let
$\mu_j$ be the law of independent uniform $X,Y$ conditioned on
$X+Y$ having nullity $j$, and write $p_j$ for the probability of
this event before conditioning. Equivalently, draw $X$ uniformly,
draw a uniform sum of the prescribed rank independently, then subtract
$X$ to obtain $Y$. Both marginals are uniform. Let $\delta\ge1$ and
$m=\ell-\delta\ge0$. In particular,

$$
p_0=\prod_{i=1}^{\ell}(1-Q^{-i})
 \ge\frac12\cdot\frac34\left(1-\sum_{i=3}^{\infty}2^{-i}\right)
 =\frac9{32}>\frac14.
$$

### Lemma 6

If $m\ge96$, there are real weights with $w_0=1$, $-2<w_\delta<0$,
and $\sum_{j\ne0,\delta}|w_j|\le1/128$ such that for real functions on $G$,

$$
\left|\sum_j w_j\,\mathbb{E}_{\mu_j} f(X)g(Y)\right|
 \le Q^{-m^2/32}\|f\|_2\|g\|_2 ,
$$

where the norms use $U_G$. For any $m\ge1$, the weights $w_0=1$,
$w_\delta=-1$, zero elsewhere, give the same inequality with
$Q^{\ell-m}/(Q^\ell-1)\le(4/3)Q^{-m}$ in place of $Q^{-m^2/32}$.

**Proof.** The first bound is a specialization of Sherstov and Storozhenko.
Use [21, Lemma 3.9 and equations (3.19)–(3.20)](note/references.bib), with numbering
from the full version. Put $h=\lfloor m/4\rfloor$ and substitute

$$
(q,n_{\mathrm{SS}},k_{\mathrm{SS}},\ell_{\mathrm{SS}},m_{\mathrm{SS}})
    =(Q,\ell,m,m-11-h,11).
$$

Here $\ell_{\mathrm{SS}}\ge m/2$ and $\ell_{\mathrm{SS}}+11=m-h\le m<\ell$.
With their rank weights $\varphi$ take $w_j=\varphi(\ell-j)$.
Their tail is at most $32Q^{-12}\le1/128$ and the constant moment
gives $|w_\delta+1|\le1/128$.

Put $H(Z)=w_j/p_j$ at nullity $j$. Under normalized Fourier transform,
its coefficient at a frequency of rank $s$ is
$\sum_r\varphi(r)\Gamma_\ell(s,r)$ in the notation of [21](note/references.bib),
since each rank law has total mass one. Negating a frequency to
conjugate the character leaves its rank unchanged. The cited bounds
give zero for $s\le h$ and otherwise at most

$$
128\|\varphi\|_1 Q^{-(m-11-h)(h+1)/2}
 \le 512Q^{-m^2/16}\le Q^{-m^2/32}
$$

in absolute value.

For the second bound the zero frequency cancels. Fix a nonzero
frequency and a row with nonzero coefficient vector $b$ in its
character. In a uniform rank-$r$ matrix expose all other rows.
Their span $L$ has dimension $s=r$ or $r-1$. Given $s$, the space
$L$ is uniform by right invariance. Thus

$$
\Pr[L\subseteq b^\perp\mid s]=\frac{Q^{\ell-s}-1}{Q^\ell-1},
$$

by counting nonzero vectors of $L^\perp$. The exposed rows contribute
a phase of modulus one. The last row is uniform on $L$ if $s=r$ and
uniform outside $L$ if $s=r-1$. Character orthogonality gives mean
zero in either case unless $L\subseteq b^\perp$. In that event the
mean of the last row's character is respectively $1$ or
$-1/(Q^{\ell-s}-1)$, since its sum over the whole space is zero.

After averaging, the absolute bias is at most
$(Q^{\ell-r}-1)/(Q^\ell-1)$ for $s=r$, and $1/(Q^\ell-1)$ for
$s=r-1$. At rank $m<\ell$ the first bound dominates. At full rank
only the second case occurs. Adding the two bounds gives
$Q^{\ell-m}/(Q^\ell-1)\le(4/3)Q^{-m}$ since $\ell\ge2$.

In both cases the signed expression is the independent
uniform average of $f(X)g(Y)H(X+Y)$. Expanding $H$ in additive
characters, Cauchy–Schwarz and Parseval bound this average in absolute
value by the largest absolute Fourier coefficient of $H$ times
$\|f\|_2\|g\|_2$.

### 6.2. Information on full-rank inputs alone

Include all public coins and the answer in the transcript $\Pi$. Private
coins of the two players are independent. Define the internal information
of a protocol under $\mu$ by

$$
\operatorname{IC}_\mu(\Pi)=I_\mu(X;\Pi\mid Y)+I_\mu(Y;\Pi\mid X).
$$

By the chain rule, including input-independent public coins here is
equivalent to conditioning both mutual informations on those coins.

### Lemma 7

Suppose a bounded-communication protocol distinguishes $\mu_0$ from
$\mu_\delta$ with error at most $1/8$ under each law. If $m=\ell-\delta \ge96$ and $\delta\ge1$, then $\operatorname{IC}_{\mu_0}(\Pi)\ge m^2\log Q/256$. If $m\log Q\ge128$, the cost is at least
$(m\log Q)/16$.

**Proof.** Use Lemma 6 with bound $2^{-\lambda}$, where
$\lambda=m^2\log Q/32$ in the first case and $\lambda=(m\log Q)/2$
in the second, since $(4/3)Q^{-m}\le Q^{-m/2}$ there. In both cases
$\lambda\ge64$. We will prove a lower bound of $\lambda/8$.

#### Clipping a leaf

Complete the protocol off the promise, truncating at the cost bound
with a fixed answer if necessary. Fix the public seed. For a fixed
leaf the messages impose one condition on each private tape given
that player's input. Independence gives a product of two nonnegative
functions. Normalize each to have uniform mean one. Thus with $q_t$
the mass of a leaf under independent uniform inputs,

$$
\Pr[\text{leaf }t\mid x,y,\text{seed}]=q_t f_t(x)g_t(y),
 \qquad \mathbb{E} f_t=\mathbb{E} g_t=1.
$$

Here $t$ includes the fixed seed in its notation. Omit zero-mass
leaves. Sums over $t$ below include integration over the public seed.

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

Under the actual law $P$ of $(X,Y,\Pi)$ on $\mu_0$, acceptance is at
least $7/8$. Clipping leaves a term unchanged unless the event
$E=\{f_\Pi(X)>2^s\ \text{or}\ g_\Pi(Y)>2^s\}$ occurs. Thus
$P(E)\ge7/8-a_0\ge1/2$. Compare with
$P_* = U_G\otimes U_G\otimes P_\Pi$, using the actual transcript
marginal on full inputs. Markov's inequality at each leaf gives
$P_*(E)\le2^{1-s}$. By binary data processing, in bits,

$$
D_{\mathrm{KL}}(P\Vert P_*)\ge P(E)\log(1/P_*(E))-1\ge(s-1)/2-1.
$$

The input marginals under $\mu_0$ are uniform, and the joint density
relative to their product is $1/p_0$ throughout its support. Hence
$I_{\mu_0}(X;Y)=\log(1/p_0)\le2$. The divergence on the left equals
$I_{\mu_0}(XY;\Pi)+I_{\mu_0}(X;Y)$. Finally the chain rule gives

$$
\operatorname{IC}_{\mu_0}(\Pi)
 =I(XY;\Pi)-I(X;Y)+I(X;Y\mid \Pi)
 \ge(s-1)/2-5\ge\lambda/8.
$$

### 6.3. From one block to the list

**Proof of Theorem 3.**

#### Embedding a block

First take $R\ge2$ and prove the lower bound for $\ell=R$.
An instance of order $R$ embeds into any larger order by zero padding.
Set $\delta=\ell-m$. First suppose $m\ge96$ or $m\log Q\ge128$. Run a protocol of cost $C$ independently
$O((1-2\varepsilon)^{-2})$ times and take a majority, reducing worst-case
error to $1/8$. This follows, for example, by applying Chebyshev to
the number of successes in an odd number of trials at least
$8/(1-2\varepsilon)^2$. We include the final answer in the cost. Denote
the amplified transcript by $\Pi$.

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
I(X_i;\Pi\mid Y_i,X_{<i},Y_{>i})
 \le I(X_i;\Pi\mid Y^M,X_{<i}).
$$

To see this, first append $Y_{<i}$ to $\Pi$. It is independent of
$X_i$ conditional on the original conditioning variables, so the
chain rule moves it to the conditioning at zero cost. The corresponding
Bob term is at most $I(Y_i;\Pi\mid X^M,Y_{>i})$ by appending $X_{>i}$.
Summing in opposite orders gives at most
$I(X^M;\Pi\mid Y^M)+I(Y^M;\Pi\mid X^M)$, at most twice the amplified
communication cost by conditioning on public coins. Lemma 7
charges $\Omega(1+m^2\log Q)$ per block. For $1\le m<96$ in this
argument the missing factor $m$ is bounded by $95$.

#### Rank zero and bounded parameters

It remains to prove $\Omega((1-2\varepsilon)^2 M)$ when $m=0$, or when
$1\le m<96$ and $m\log Q<128$. Encode one pair of bits in each block.
For inputs $00,01,10,11$ realize the sums
$I,P,J,P+J-I$ using Alice's choices $0,J-I$ and Bob's $I,P$.
Take both $P,J$ equal to the identity outside the indicated subspace.
If $Q>2$, on a $\delta$-space set $P=aI$, $J=(1-a)I$ with
$a\notin\{0,1\}$. For $Q=2$ and $\delta\ge2$, on this space use a
direct sum $P$ of companion matrices of $x^2+x+1$ and $x^3+x+1$,
and $J=I+P$. Every integer at least two is a sum of twos and threes.
Neither polynomial vanishes at zero or one. When $Q=2$ and $\delta=1$,
on the first two coordinates use instead
$P=\left(\begin{matrix}0&1\\1&0\end{matrix}\right)$ and
$J=\left(\begin{matrix}1&1\\0&1\end{matrix}\right)$.
In each case $P,J$ are invertible and only the last sum loses rank,
by exactly $\delta$.

If $R=1$ and $\ell\ge2$, let $P=e_1 e_1^\top$, $J=e_1 e_2^\top$ and
$U=P+J$. Give Alice choices $0,J-U$ and Bob choices $U,P$.
The four sums $U,P,J,0$ have ranks $1,1,1,0$ over every field.
For $\ell=1$ and $Q>2$ the scalar construction above works.
In all these reductions Lemma 5 on $M$ bit pairs gives the
claim, since each acceptance gap is at least $1-2\varepsilon$. For the
exceptional binary scalars the XOR of all sums changes on one defect.

#### Upper bound with one budget

Use the projection test of [21, Theorem 3.16](note/references.bib) with a common
budget across all blocks.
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
$b=64(M+\lceil\log(1/\varepsilon)\rceil)$ trials. A low block can never be
certified. On an all-high input let $Y$ count successes in $b$ trials,
counting every trial after completion as a success. Conditional on any
history, the next success indicator $I$ has
$\mathbb{E}[2^{-I}\mid\text{history}]\le 1-1/64$. Iterating and applying
Markov's inequality gives

$$
\Pr[Y<M]\le 2^M\mathbb{E} 2^{-Y}\le 2^M(1-1/64)^b
 \le 2^{M-b/64}\le\varepsilon.
$$

This is a single budget for the list, with no union bound over blocks.

## 7. Relation to prior work and remaining gaps

#### The input model

Rank algorithms can receive an unknown matrix entry by entry
or row by row [9, 21](note/references.bib). Here all possible rows are public.
An unknown row of the embedded problem determines the address of
a membership bit. Chakrabarti, Cormode and McGregor [8](note/references.bib)
study random allocation of inputs in communication and streaming.
Our comparison in Lemma 4 has to preserve the law of an
entire labeled set across an arbitrary distribution of orders.
Codeword testing [19](note/references.bib) asks whether the streamed symbols belong
to a code. Our question is whether the visible positions suffice to
recover every codeword. Dalai [10](note/references.bib) studies incidence matrices
for computing algebraic immunity. Bhandari et al. [4](note/references.bib) study
dimensions of vanishing spaces for random sets.

#### Learning from samples

A similar memory scale occurs in a different observation model.
Garg, Raz and Tal [11, Corollary 7 of v1](note/references.bib) give a lower bound of
$\Omega(Kn/d)$ bits or $2^{\Omega(n/d)}$ samples for learning a
degree-at-most-$d$ polynomial from independent examples. Here the
stream already contains $2^n$ observations, and only a single rank
decision is required. At $d=1$, the distinction between samples from
the ambient space and from a hidden half-dimensional subspace in
Garg, Kothari and Raz [12](note/references.bib) also has a quadratic memory or
exponential sample tradeoff. Samples of present points do not supply
the intervening absence bits in a permutation chosen by the algorithm.
Constant-pass learning bounds such as [18](note/references.bib) likewise concern
a stream of examples. These comparisons do not yield the product
bound (1).

#### What is charged on full inputs

Sun and Wang [23](note/references.bib) study distributed singularity.
Li et al. [17](note/references.bib) analyze a single sum shared among several players.
Sherstov and Storozhenko [21](note/references.bib) obtain tight bounds for two prescribed
ranks of one sum over finite fields. Theorem 3 concerns one
classical decision on many separate sums. Its proof uses their signed
estimate at large rank in Lemma 6.

Braverman and Weinstein [5](note/references.bib) lower-bound information by the logarithm
of inverse discrepancy under the same distribution. On $\mu_0$ alone
the output is constant, so the full rectangle has discrepancy one.
Kerenidis et al. [15](note/references.bib) relate information cost to a relaxed
partition bound via protocols that can abort. An information lower
bound on a mixture need not specify how much is paid on full inputs.
Chakrabarti et al. [7](note/references.bib) analyze information and corruption under
rectangular distributions. Conditioning a sum to be invertible makes
its two summands correlated.

The embedding follows the one-sided direct sum of
Göös et al. [14, Lemma 15](note/references.bib). Their Lemma 16 has an additive
term logarithmic in communication. In Lemma 7, clipping
and $I_{\mu_0}(X;Y)\le2$ give a constant additive loss.
Suruga [24, Theorem 3](note/references.bib) studies limiting cost per copy for
OR with zero false positives. Here we allow two-sided error and
require correctness only up to one low block. In the symmetric
composition bound of Sawettamalya [20, Theorem 1.3](note/references.bib), the
multiplicative quantity at a transition from weight zero to one
is $\min\{1,M\}=1$. That formula alone does not give the factor $M$.

#### Limits of the bounds

For $n=2d+1$ the binary lower bound is $\Omega_\varepsilon(2^n/\sqrt n)$
and the upper bound is $O(2^n)$. A construction changing only rows
of weights $d,d+1$ has just $O(2^n/\sqrt n)$ positions to vary.
A stronger lower bound would have to involve more of the table.
For fixed $d$ the one-pass bounds match, but (1) gives no
matching space upper bound as a function of growing $p$.
With different permutations a private address can switch halves
between passes. For adaptive orders even the first half depends on
the labels. Both changes break the simulation of Section 2.

#### Verification

Lean 4 checks the signed kernel and nullity identity in (3)
and the single-exception block triangular nullity argument over arbitrary
fields. It also checks selected binary incidence, dimension and finite
averaging statements. The concrete encodings, their incidence and
concentration estimates, the information and simulation arguments,
the algorithm and the main theorems are paper proofs. The companion
[repository](https://github.com/khanukov/Streaming-Space-Lower-Bounds)
gives the correspondence.

## References

See the [numbered list](note/Streaming-AI-short.pdf) and [BibTeX database](note/references.bib).

## AI Disclosure

OpenAI ChatGPT and Codex contributed to all sections, including
mathematical constructions and proofs, literature searches, checking,
drafting, typesetting and the Lean and Python software. Two other AI tools,
identified by the author as Opus 5.5 and Gemini Neon, provided feedback
on drafts. AI-assisted reviews suggested storing basis addresses,
layering the matrix instances, using a direct sum, varying the rank gap
and seeking a second family of codes. They also drew attention to the
specialization of the rank estimate and to related work on learning
from samples. The author bears full responsibility for the arguments,
including all steps outside the formal development, and for the
originality, citations and presentation of the work.
