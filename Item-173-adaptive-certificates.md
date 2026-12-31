# Adaptive estimates for the fixed sector

**Item 173, round four · Partial negative result (T-nogo)**

How much information must pass between the two prime ranges if a proof estimates the numerical error of a separated approximation? For a density-one set of even targets, a continuous protocol with no rank correction needs $(1-o(1))D_N$ real messages to achieve one-copy error $o(N)$ on the full table at fixed radius. Sending $D_N$ coordinates suffices. In the model allowing exact affine messages and bits, a fixed fractional shortfall in real messages still costs at least a constant times $N$ after taking roots if the number of bits per row per copy is bounded. The obstruction holds for every copy number. It concerns the cost of a proof and leaves the signed estimate open.

## 1. The numerical table

Use the fixed price, arrays, kernel and score of §3 of the problem throughout. In particular $P_p(b)=\log(\|F_B\|_2/\|F\|_2)\le-\log 2$ at the stated threshold. Write $S=T^\times(N)$, $U=\lfloor N^{1/5}\rfloor$, $D=D_N=\pi(N/(2U))$. At degree $h e_B$ in a nonzero sector entry all $h$ factors have degree $e_B$. Dividing the sector sum by $\varphi(N)^h$ gives $S^h$. Expand only the finite sums already in its entries. The one-copy real table, indexed by primes $q\le N/(2U)$ and $r<N$, has entries

$$
M_{qr}=(\log q)(\log r)
\sum_{\substack{i,l\ge1,\ m>U,\ q^i>U\\
 k=mq^i\in\Omega,\ N-k=r^l}} a_m,
\qquad \sum_{q,r}M_{qr}=S .
$$

Here $\Omega=\{1\le k<N/2:(k,N)=1\}$ and $a_m=\sum_{d\mid m,\ d>U}\mu(d)$. All logarithms in the table have their actual values. For $t\ge1$, collect $M^{\otimes t}$ by the multisets of row and column primes. The entry $M^{[t]}_{\alpha\beta}$ is the sum over all ordered tuples with these two multiplicity vectors. No factorial is divided out.

**The part retained for the error estimate.** For a fixed $0<\delta<1/2$ put

$$
d=\lfloor(1-\delta)D\rfloor,\qquad m=b_t(d)=\binom{d+t-1}{t}.
$$

The theorem supplies $d$ primes $q>\sqrt N$ and disjoint sets of primes $R_q\subset(N/2,N)$. Let $C$ be the rectangular submatrix of $M^{[t]}$ on **all** multisets of size $t$ from these $d$ rows and **all** multisets of size $t$ from $\bigcup_q R_q$. Thus $C$ has $m$ rows. The sets will avoid every label in $\mathcal S_N$ of §4.7 as well as additional labels selected by the proof.

A proof may process every entry outside this rectangle separately. The procedure also has access to the exact signs, prime factorizations and values inside it. Section 11 gives the consequence for proofs using the full table, where there is no need to specify a rectangle in advance.

<!-- PAGE -->

## 2. What the certificate must pay for

Choose any factorization $h=tj$ into positive integers. Introduce **real test weights** $x,y$ on the rows and columns of $C$, each coordinate in $[1-\rho,1]$, where $0<\rho\le1$. Take any real matrix $K$ of rank at most $R$, a scalar $c$ and vectors $u,v$, all real. Budgets $R,g,b$ are nonnegative integers. Define

$$
P(x,y)=c+u^Tx+v^Ty+x^T(C+K)y,
\qquad \Phi(x,y)=P(x,y)^j . \tag{1}
$$

Only $(\mathbf1,\mathbf1)$ is used for the sector. To see exactly what can be set aside, let $A$ be the sum of entries outside $C$ in $M^{[t]}$, minus $c+u^T\mathbf1+v^T\mathbf1+\mathbf1^TK\mathbf1$. With $P_*=P(\mathbf1,\mathbf1)$, the identity used at the actual input is

$$
S^h=\sum_{i=1}^{j}\binom ji A^i P_*^{j-i}+\Phi(\mathbf1,\mathbf1). \tag{2}
$$

No pressure is evaluated at a test weight. All choices can depend on $N,F,G$, the entire normalized array, the signs, all logarithms, the pressure, the exact all-ones multiplier, and arbitrary further arithmetic information. This includes exact treatment of all words touched by §4.7. Data depending on the variables $x,y$ during approximation must pass through the following interface.

**Adaptive interaction.** One party sees $x$, the other $y$. The public data and the previous messages fix the speaker, message type and stopping rule. A message then depends only on the speaker's input. The transcript $\tau$ is the list of messages. Use either of these deterministic rules.

* **Continuous.** The entire transcript is a continuous map to $\mathbb R^g$ with a fixed number of slots. The messages may be nonlinear.
* **Affine and binary.** Each path uses at most $g$ exact real messages and $b$ bits. For fixed previous messages an exact message is affine in the speaker's input. A bit can be any Borel yes-or-no test of that input. Choices of coefficients, tests and stopping can be adaptive. No regularity across histories is required.

At the end, the approximation may be $L_\tau(x)+H_\tau(y)$ for completely arbitrary functions. The certificate may use arbitrary signed cancellation between this approximation at the actual input and the sum over $i$ in (2). A separately charged uniform absolute error $E_0$ costs at least $E_0^{1/h}$ in the returned bound. The theorem actually needs only the weaker charge on the next page.

<!-- PAGE -->

## 3. The theorem

For a rectangle with corners $(x,y),(x',y),(x,y'),(x',y')$ write $\Delta\Phi=\Phi(x,y)-\Phi(x',y)-\Phi(x,y')+\Phi(x',y')$. Define

$$
\mathcal E=\tfrac14\sup\{ |\Delta\Phi|:\text{ all four corners have the same transcript}\}.
$$

Both terminal functions disappear in this difference. Hence any uniform absolute approximation error is at least $\mathcal E$. We allow **any** sound bound $B_N$ for $|S|$ that pays $B_N\ge\mathcal E^{1/h}$ under this interface. This includes estimates by interpolation from three corners of a transcript rectangle with the fourth-corner error bounded by $4\mathcal E$. The rule concerns error. The values of $|\Phi|$ at other inputs may be arbitrarily large.

**(T-nogo) Adaptive numerical approximation.** Fix $0<\delta<1/2$, put $L=\log X$, and take $X\ge\max\{\exp(10^{40}),X_0(\delta)\}$. Outside $O_\delta(X^{4/5}L^4)$ even $N\in(X,2X]$, for every set $E$ of at most $c_\delta X/L^2$ additional labels, there are rows and sets $R_q$ as in Section 1, with $N-r\notin\mathcal S_N\cup E$. They work simultaneously for every $t,j,\rho$, and all choices in (1) and Section 2. Write $k=m-R-g$ and assume $k\ge\delta m$. Then

$$
\boxed{\quad B_N\ \ge\ \mathcal E^{1/h}\ \ge\
 c_\delta N\rho^{2/t}\,2^{-b/[h(k-\mathbf1_{j>1})]} .\quad} \tag{3}
$$

Take $b=0$ under the continuous rule. Constants denoted $c_\delta,C_\delta$ may change at each occurrence. The dimensions are large enough that all denominators are positive.

**Restriction to the actual path.** For affine messages alone there is also a local version. Use $[1-\rho,1+\rho]$ and take the supremum only over rectangles having $(\mathbf1,\mathbf1)$ as one corner, all four corners giving its transcript. Denote this charge by $\mathcal E_*$. Then (3) holds with $\mathcal E_*$ in place of $\mathcal E$ for certificates paying only this charge. Section 11 proves this version.

**Upper bound.** On the selected submatrix under the affine and binary rule, there are choices with uniform approximation error on the original box satisfying

$$
E_0^{1/h}\le C_\delta N\rho^{2/t}\,2^{-b/(hk)}\qquad (k>0). \tag{4}
$$

With $R+g\ge m$ zero error is possible under either rule. These upper statements concern only the approximation. They say nothing small about the signed part of (2).

In particular, for fixed $C_0,C_1$ the cost stays $\gg_{\delta,C_0,C_1} N$ when $\rho\ge e^{-C_0t}$ and $b\le C_1hm$. At $t=1$ this allows the same real prime weights to be reused in arbitrarily many copies. At $t=h$ it allows a separate weight for each collected multiset. Both extremes and all intermediate divisors of $h$ are covered.

<!-- PAGE -->

## 4. Proof · obtaining the prime rows

We use §4.9 only at **one copy**. In particular the description of how its special labels were constructed is unnecessary. Invoke its stated theorem with gap $\delta/2$, and write $\mathcal C$ for its set of labels. Keep the same exceptional targets and its full allowance for $E$. The projected one-copy coefficient matrix is exactly the columns of $M$ for primes $r$ with $N-r\in\mathcal C\setminus E$, padded with zeros if necessary. Indeed all reflected proper powers disappear in this projection.

Let $w_q$ be the sum of absolute values in row $q$ of these columns. Write $a>0$ for the one-copy lower-bound constant in §4.9, and put $w=aN/(2D)$. At least $d$ rows with $q>\sqrt N$ have $w_q\ge w$.

To prove this, suppose there were fewer. Remove the rows $q\le\sqrt N$ and all the large rows of weight at least $w$. Their number is at most $d+\pi(\sqrt N)\le(1-\delta/2)D$ for large $X$, since $D\sim(5/8)N^{4/5}/\log N$. In the notation of §4.9 put the removed rows in its separated part, the terms killed by its projection in its $H$, and the residual rows in $J$. This has zero extracted factors and allowed rank since $s_1$ is the identity. Factoring each monomial of coefficient $z$ with factors of magnitude $\sqrt{|z|}$ shows

$$
\Gamma(J)\le\sum_{q\ \mathrm{remaining}}w_q\le Dw=aN/2,
$$

contrary to the quoted lower bound $aN$. This is the only invocation of a polynomial certificate in the proof of the obstruction.

Choose any $d$ such large rows. Each surviving column $r$ has at most one nonzero entry among them. Two different primes $>\sqrt N$ cannot both divide $N-r<N/2$, and $q^i\mid N-r$ forces $i=1$. A nonzero entry is bounded in absolute value by $(\log N)^2 |a_{(N-r)/q}|$. For any fixed $\epsilon>0$, the divisor count of $n$ is at most $C_\epsilon n^\epsilon$. Indeed $l+1\le 2^l\le p^{\epsilon l}$ for $p\ge2^{1/\epsilon}$, and the finitely many smaller primes cost at most the product of $\sup_{l\ge0}(l+1)p^{-\epsilon l}$. Taking $\epsilon=1/10$ gives an entry bound $o(w)$.

Stop adding nonzero columns in each row as soon as its absolute mass reaches $w$. The selected column sets $R_q$ are disjoint and their row masses $w'_q$ satisfy

$$
w\le w'_q\le 2w,\qquad c_\delta N\le dw\le C_\delta N . \tag{5}
$$

<!-- PAGE -->

## 5. Proof · retaining the scale at all powers

Each column $\beta$ of $C$ belongs to a unique row $\alpha$, obtained by replacing every $r\in R_q$ by $q$. All ordered products contributing to that column have the same sign. Hence its row's absolute mass is

$$
\lambda_\alpha=\sum_\beta |C_{\alpha\beta}|
  =\frac{t!}{\prod_i\alpha_i!}\prod_i (w'_i)^{\alpha_i},
\qquad \sum_\alpha\lambda_\alpha=\Big(\sum_i w'_i\Big)^t\le(C_\delta N)^t . \tag{6}
$$

Here $i$ runs over the $d$ chosen primes. We need a geometric mean bound, since individual multinomial coefficients can be small. With $\log^+ u=\max(0,\log u)$ we claim

$$
\sum_{\alpha}\log^+\frac{N^t}{m\lambda_\alpha}\le C_\delta tm. \tag{7}
$$

Take $\alpha$ uniform on all $m$ weak compositions of $t$. The generating function for the sum of $\alpha_1(\alpha_1-1)$ is $2z^2(1-z)^{-d-2}$. Comparing coefficients and summing over coordinates gives

$$
\mathbb E\sum_i\alpha_i^2=t+\frac{2t(t-1)}{d+1}.
$$

Using $t!\ge(t/e)^t$, $\alpha_i!\le\alpha_i^{\alpha_i}$ with $0^0=1$, (5), and $m\ge((d+t-1)/t)^t$, the ratio in (7) is at most

$$
\left(\frac{C_\delta d}{d+t}\right)^t\prod_i\alpha_i^{\alpha_i}
\le\left(C_\delta\,\frac{d\sum_i\alpha_i^2}{t(d+t)}\right)^t .
$$

The second step is weighted AM-GM with weights $\alpha_i/t$. The expectation of the quantity inside the last parentheses is bounded in terms of $\delta$ alone. Now $\log^+ u\le u$ yields (7).

Put $D_*=\operatorname{diag}(\lambda_\alpha)$. For every subspace $V\subset\mathbb R^m$ of dimension $s\ge\delta m/2$, its orthogonal compression satisfies

$$
\det(D_*|_V)^{1/s}\ge (c_\delta N)^t/m . \tag{8}
$$

Indeed each product of $s$ different diagonal entries has this lower bound after taking its $s$-th root, by (7). If $U_V$ is an orthonormal frame, Cauchy-Binet expresses $\det(U_V^TD_*U_V)$ as a convex combination of these products, with the squared minors as weights. In particular, any $s$ diagonal entries have sum at least $s(c_\delta N)^t/m$.

<!-- PAGE -->

## 6. Proof · finding a region of constant sign

Write $a_0=1-\rho/2$, $a_1=\rho/2$, and $\kappa=a_1^2$. For $p,z\in[-1,1]^m$ use only the following tests, with $\alpha(\beta)$ the unique row of column $\beta$. Put

$$
x_\alpha=a_0+a_1p_\alpha,\qquad
y_\beta=a_0+a_1\operatorname{sgn}(C_{\alpha(\beta),\beta})z_{\alpha(\beta)} .
$$

Each party can make its own substitution. The result in (1) is of the form

$$
P_0(p,z)=c'+u'^Tp+v'^Tz+\kappa p^T(D_*+J)z,\qquad \operatorname{rank}J\le R. \tag{9}
$$

This follows by multiplying $K$ on the right by the signed column assignment matrix. In particular no independence of the logarithms is involved.

Let $M_0=\max |P_0|$ on the two cubes. There is $w_0\in[-1,1]^m\cap\ker J$ with at least $m-R$ saturated coordinates. Here saturated means of modulus one. At an extreme point, fewer active coordinate constraints would leave a nonzero direction in the kernel in which one could move both ways. Taking the alternating difference at $(\pm w_0,\pm w_0)$, and using (8), gives

$$
M_0\ge\kappa w_0^TD_*w_0\ge\kappa(c_\delta N)^t . \tag{10}
$$

Choose a maximizing pair $(p_*,z_*)$. Put $\theta=1/16$ and use the smaller cubes

$$
p=(1-\theta)p_*+\theta P_1,\qquad
z=(1-\theta)z_*+\theta Z_1,\qquad P_1,Z_1\in[-1,1]^m .
$$

Denote (9) in these new coordinates by $Q(P_1,Z_1)$. Separate affinity expresses each value as a convex combination with weight $(1-\theta)^2$ on the maximizing value. Since $2(1-\theta)^2-1>1/2$, $Q$ has constant sign, $M_0/2\le |Q|\le M_0$, and its mixed coefficient matrix is $\kappa\theta^2(D_*+J)$. For any two values $s_1,s_2$ in this interval of constant sign,

$$
|s_1^j-s_2^j|\ge j(M_0/2)^{j-1}|s_1-s_2| . \tag{11}
$$

This step is needed for even $j$. A large difference before taking powers could otherwise vanish.

**Rectangle property.** For each transcript, the pairs giving it form a product set. At each successive message only one side is restricted, because the earlier messages have already been fixed. This argument also applies to the restricted cubes above.

<!-- PAGE -->

## 7. Proof · continuous messages

Write $Q(P_1,Z_1)=q_0+\ell_1(P_1)+\ell_2(Z_1)+\kappa\theta^2P_1^T(D_*+J)Z_1$ with $\ell_i$ linear. Factor $J=J_1J_2$ with $R$ rows in $J_2$. Put $n=g+R+2$. For large $X$, $m-n\ge\delta m/2$.

There is a continuous odd map $v:S^n\to[-1,1]^m$ with at least $m-n$ coordinates of modulus one everywhere. Take $m$ linear forms in $n+1$ variables, any $n+1$ independent, for instance evaluation of a degree-at-most-$n$ polynomial at distinct points. The $(n+1)$-st smallest absolute form value on the unit sphere has positive minimum. Divide the forms by this minimum and clip to $[-1,1]$.

Apply the antipodal coincidence fact below to the continuous map into $\mathbb R^n$ given by the next display. Here $\tau$ includes all preceding input substitutions.

$$
s\longmapsto
\big(\tau(v(s),v(s)),\ J_2v(s),\ \ell_1(v(s)),\ \ell_2(v(s))\big).
$$

At a coincident antipodal pair write $w_1=v(s)$. All the appended linear quantities vanish, and the rectangle property gives one transcript on all four pairs $(\pm w_1,\pm w_1)$. The two diagonal values of $Q$ are $q_0+D_0$ and the two cross values $q_0-D_0$, where

$$
D_0=\kappa\theta^2 w_1^TD_*w_1\ge\kappa(c_\delta N)^t
$$

by (8). Applying (11) gives $\mathcal E\ge j(M_0/2)^{j-1}D_0$. By (10) and $h=tj$ this is (3) with $b=0$.

**Antipodal coincidence, with proof.** A continuous $f:S^n\to\mathbb R^n$ has $f(s)=f(-s)$ somewhere (Borsuk-Ulam). Otherwise normalize $f(s)-f(-s)$ to maximum coordinate modulus one. On a sufficiently fine antipodal triangulation label vertices by the signed index of a largest coordinate, breaking ties by smallest index. Uniform continuity excludes complementary labels on an edge. Use subdivided cross-polytope boundaries, radially projected, so the nested coordinate spheres and their hemispheres are subcomplexes.

Call a simplex alternating if its labels in increasing absolute order have distinct magnitudes and alternating signs. In dimension $i\ge1$, the parity of facets alternating from a positive sign equals the indicator of an alternating simplex. For a repeated magnitude deletions pair off. With distinct magnitudes a single adjacent sign repetition gives two or zero successful deletions, multiple repetitions give zero, and a fully alternating list gives one. Sum over a hemisphere of $S^i$. Interior facets cancel, and positive alternating facets on its boundary count, by antipodality, all alternating top simplices in a hemisphere of $S^{i-1}$. Starting from one vertex in dimension zero gives odd parity at $i=n$, impossible with only $n$ magnitudes.

<!-- PAGE -->

## 8. Proof · exact affine messages and bits

Use the coordinates $P_1,Z_1$ from Section 6. Maintain a product of Borel sets in two translates of a common subspace $V$. Measure each by standard Gaussian probability in $V$ after subtracting the closest point of its translate to the origin. Initially $V=\mathbb R^m$ and the product of probabilities is $p_0^{2m}$, with $p_0=\Pr(|\mathcal N(0,1)|\le1)>0$.

**Slicing rule.** To fix a linear functional on one set, restrict both sets in parallel to a level of that functional, choosing their levels independently. Gaussian disintegration along the unit normal gives levels of at least the previous probabilities. The common dimension decreases by at most one. A constant functional needs no slice. First do this for the $R$ rows of $J_2$ so that $V\subseteq\ker J$. Now follow the protocol. Fix each real message by the slicing rule, and each bit by taking its more probable value on the speaking side. Every history is fixed before making the next choice. At the resulting leaf there are product sets $U_1,U_2$ of common direction dimension at least $k$, whose probability product is at least $p_0^{2m}2^{-b}$.

Pick $z_0\in U_2$. If $j>1$ use one more slice to make $Q(p,z_0)$ constant for $p$ on the first side, retaining a parallel slice on the second. The original $z_0$ remains available as an anchor at the leaf even if it lies outside the last slice. Denote the retained sets by $A_1,A_2$, their direction space by $V$, and its dimension by $s\ge k-\mathbf1_{j>1}$.

For $p,p'\in A_1$ and $z\in A_2$, comparison with the anchor gives $|Q(p,z)^j-Q(p',z)^j|\le4\mathcal E$ when $j>1$. Apply (11) and subtract for two choices $z,z'$. For $j=1$ use the original rectangle difference directly. Since $z-z'\in\ker J$, both cases give

$$
|(p-p')^TD_*(z-z')|\le T_0,
\qquad T_0=\frac{8\mathcal E}{\kappa\theta^2 j (M_0/2)^{j-1}} . \tag{12}
$$

Identify the two translates with $V$. Write $H_i$ for the closed convex hull of $A_i-A_i$. These are centrally symmetric convex bodies since the sets have positive measure. Each $H_i$ contains a translate of $A_i$. The Gaussian density is at most $(2\pi)^{-s/2}$, whence, writing $|\cdot|$ for volume,

$$
|H_1|\,|H_2|\ge (2\pi)^s p_0^{2m}2^{-b}. \tag{13}
$$

<!-- PAGE -->

## 9. Proof · converting volume to error

Let $H^\circ=\{y:\sup_{x\in H}\langle x,y\rangle\le1\}$. By convexity and (12), $(D_*|_V)H_2\subset T_0 H_1^\circ$, using the compression from (8). The symmetric volume product bound proved below yields

$$
(2\pi)^s p_0^{2m}2^{-b}
\le |H_1|\,|H_2|
\le \frac{T_0^s}{\det(D_*|_V)}
       \left(\frac{2\pi e}{s}\right)^s .
$$

Thus $T_0\ge(s/e)p_0^{2m/s}2^{-b/s}\det(D_*|_V)^{1/s}$. Using $s\ge\delta m/2$ and (8) gives $T_0\ge(c_\delta N)^t 2^{-b/s}$. Now (12) and (10) imply

$$
\mathcal E\ge (c_\delta N)^h\rho^{2j}2^{-b/s}.
$$

Taking roots and using $s\ge k-\mathbf1_{j>1}$ proves (3). This argument uses Borel regularity only along a single path. No integration over a space of transcripts is needed.

**Symmetric volume product, with proof.** For an origin-symmetric convex body $H$ in dimension $s$, we use $|H|\,|H^\circ|\le |B_2^s|^2\le(2\pi e/s)^s$, with $B_2^s$ the Euclidean unit ball. The second inequality follows by integrating $\exp(-s|x|^2/2)$ over the ball and over the whole space.

First, the midpoint sum of two convex bodies of equal volume has at least that volume. Here is a short slicing proof by induction, starting with intervals. Rescale both volumes to one. At the same cumulative volume $u\in(0,1)$ let the two parallel sections have areas $a,b$. The derivative of the average height is $(a^{-1}+b^{-1})/2$. In dimension $l$ the section of the midpoint sum at that height has area at least $((a^{1/(l-1)}+b^{1/(l-1)})/2)^{l-1}\ge\sqrt{ab}$. This uses the full lower-dimensional concavity inequality, which follows from its equal-volume midpoint case by dyadic interpolation for unit-volume bodies, continuity, and rescaling the two bodies separately. The product of the two bounds is at least one. Integration in $u$ proves the induction.

Center the parallel chords of $H$ perpendicular to a hyperplane through zero, obtaining $H'$. It has the same volume. For $t\ge0$, the polar section of $(H')^\circ$ at height $t$ contains the midpoint sum of the sections of $H^\circ$ at $t,-t$. Indeed, with chord $[a(x),b(x)]$ and polar points $(y,t),(z,-t)$, averaging their inequalities at the top and bottom gives
$$
\left\langle (y+z)/2,x\right\rangle+t\,(b(x)-a(x))/2\le1.
$$
This is the polar inequality at the top of the centered chord, hence throughout it. The sections have equal volume by symmetry. The midpoint result and integration show $|(H')^\circ|\ge |H^\circ|$.

<!-- PAGE -->

## 10. Completion of the proof and the upper construction

To finish the volume product argument, enclose $H$ between two origin-centered balls of positive radii. Within these same inclusions, minimize the second moment $\int_K |x|^2\,dx$ over origin-symmetric convex bodies $K$ of volume $|H|$ and polar volume at least $|H^\circ|$. A minimizer exists. Indeed the support functions on the sphere are uniformly bounded and Lipschitz, so a subsequence converges uniformly by a diagonal selection on a countable dense set. Its limit is the support function of a convex body, as is seen by intersecting its supporting half-spaces and taking limits of maximizing points in each direction. The common inner radius turns uniform convergence into inclusions between dilates by factors tending to one. These imply convergence of volumes, polar volumes and moments.

Centering the chords preserves both ball inclusions and all constraints. It strictly decreases the moment unless the chords are already centered almost everywhere, by the integral of the squared displacement times chord length. Equality almost everywhere implies equality of the convex bodies, since they are closures of their interiors. Thus the minimizer is reflection symmetric about every hyperplane through zero, hence is a ball. This proves the required volume product bound. Dimension one follows immediately from intervals.

**Upper construction for the approximation.** Suppose $R+g<m$. Cancel any $R$ rows of $C$ by taking $K$ to be their negatives and zero elsewhere. Write $W=C+K$ and use the permitted affine terms in (1) to form

$$
P(x,y)=(x-a_0\mathbf1)^TW(y-a_0\mathbf1).
$$

Transmit $g$ remaining $x$ coordinates exactly. For each of the last $k$ coordinates transmit its interval in a uniform subdivision into $2^{\lfloor b/k\rfloor}$ parts, using a fixed tie convention. The second party knows $y$ and can use the midpoint reconstruction $\widehat x$. Set the first terminal function to zero and the second to $P(\widehat x,y)^j$.

By (6) both base magnitudes are at most $\kappa(C_\delta N)^t$. Their difference is at most $\kappa(C_\delta N)^t2^{-\lfloor b/k\rfloor}$. Factoring a difference of powers gives

$$
E_0\le j\,\kappa^j(C_\delta N)^h\,2^{-\lfloor b/k\rfloor}.
$$

Since $(2j)^{1/h}\le2$ for $h\ge j\ge1$, this proves (4). If $R+g\ge m$, cancel up to $R$ rows and send every remaining coordinate exactly. The same exact protocol has a continuous transcript. This proves the upper assertions of (T-nogo).

The factor $2/t$ in the exponent of $\rho$ comes from one variation in each input per group of $t$ copies. At $j=1$ the exponents of $2$ in (3) and (4) coincide. For $j>1$ the lower bound spends one dimension on an anchor.

<!-- PAGE -->

## 11. The actual path and the full table

**Proof of the actual-path assertion in (T-nogo).** Follow the affine protocol at $(\mathbf1,\mathbf1)$ and freeze the affine functionals on this path. Now substitute

$$
x_\alpha=1+\rho p_\alpha,\qquad
y_\beta=1+\rho\operatorname{sgn}(C_{\alpha(\beta),\beta})z_{\alpha(\beta)}
$$

on the two unit cubes. The resulting base has the form

$$
P_*+l(p)+l'(z)+\rho^2 p^T(D_*+J)z
$$

with $l,l'$ linear and $\operatorname{rank}J\le R$. In the common coordinate space $\mathbb R^m$ intersect the kernels of $J,l,l'$ and the linear parts of all frozen messages, pulling each back on its speaking side. The dimension is at least $m-R-g-2\ge\delta m/2$.

Choose a cube point $w_2$ in this subspace with at least that many saturated coordinates, as in Section 6. For every $p,z\in\{0,\pm w_2\}$ the transcript is the actual one, by induction along the frozen path. In the rectangle $\{0,w_2\}\times\{0,\sigma w_2\}$, three base values equal $P_*$ and the last equals $P_*+\sigma D_2$ with $D_2=\rho^2 w_2^TD_*w_2\ge\rho^2(c_\delta N)^t$ by (8). Choose $\sigma$ to agree with the sign of $P_*$, either sign at zero. Consequently

$$
4\mathcal E_*\ge (|P_*|+D_2)^j-|P_*|^j\ge D_2^j .
$$

This completes (T-nogo). Two-sided variations matter here. On the original one-sided box, the sum of the coordinates can identify the all-ones vector.

**Corollary for the full table.** Suppose (1) uses all of $M^{[t]}$. Fix $0<\eta<1/2$, put $n_0=b_t(\lfloor(1-\eta)D\rfloor)$, and suppose

$$
R+g\le n_0,\qquad b\le C_1 h n_0,\qquad \rho\ge e^{-C_0t}.
$$

Then the error charge still costs $\gg_{\eta,C_0,C_1}N$ on the stated density-one set. Use $\delta=\eta/4$ and freeze every weight outside the selected rows and columns at one. This gives exactly (1), since the restriction of the correction has rank at most $R$ and the other terms are affine. Protocols restrict with the same budgets, and every tested rectangle is still available. For $a=\lfloor(1-\eta)D\rfloor$,

$$
\frac{n_0}{m}=\prod_{i=0}^{t-1}\frac{a+i}{d+i}\le\frac ad\le 1-\delta
$$

eventually, uniformly in $t$. Conversely the whole table has at most $b_t(D)$ rows, so rank corrections and exact transmissions totaling $b_t(D)$ suffice for zero error. Thus at fixed radius the one-copy lower threshold is asymptotically sharp for the approximation.

<!-- PAGE -->

## 12. Consequences and limits

**Why this adds a class.** A large error can be forced even when a procedure identifies the all-ones multiplier exactly and accepts no other multiplier. The quantity tested is a four-corner difference after arbitrary signed corrections on each side, which can depend on the transcript. No common upper bound on perturbed sector values is needed. The prime variables in §4.9 are used only to import a fact about the actual one-copy table. In (1) the new weights are real arguments of a numerical approximation on a small box. Neither an identity in prime-logarithm variables nor a projective norm bound on the residual is required.

For example, a bit may test whether the first input is exactly $\mathbf1$. A second bit can do the same on the other side. This isolates the central input in a singleton leaf. The affine and binary rule still covers it because a separately certified uniform error must control other leaves. That argument gives no bound on the singleton alone. The actual-path assertion excludes bits. More generally, arbitrary Borel tests can partition the box by arithmetic or discontinuous rules with no bound on the polynomial complexity of the terminal functions.

**Corollary for uniform bounds.** Take $\rho\ge e^{-C_0t}$, $R+g\le(1-\delta)m$ and $b\le C_1hm$, with fixed $C_0,C_1$. The bound in (3) is at least $c_{\delta,C_0,C_1}N$ on one common set of density one, even after optimizing over all the allowed choices. Intersecting with §4.6 shows this cost also occurs where the actual signed sum is small. Any auxiliary premise true on every sufficiently large even integer leaves (3) in force. This applies equally to a premise specific to the all-ones input. All three verdicts below follow from this corollary.

| Route | Verdict within this interface | Reason |
|:--|:--|:--|
| Construction | **Refuted** | The error cost alone prevents a uniform $o(N)$ bound. |
| Conditional reduction | **Refuted** | A true uniform premise cannot remove the same lower bound. |
| No-go | **Delivered** | The common exceptional set is $o(X)$ and the bound holds for every permitted copy number. |

**What remains open (P).** The signed part of (2) still needs a uniform estimate even at zero approximation error. A proof may charge only a central error, cancel the error against the signed part, use other information rules, or avoid these approximations entirely. No unrestricted no-go, bridge, or reduction satisfying N1–N5 follows here. The uniform estimate for $T^\times(N)$ and hence for $T(N)$ remains open in this analysis.

All arguments use finite sector identities. The grouping $h=tj$ is ordinary multiplication of finite sums, so there is no blocked transform or counting threshold. The only arithmetic starting point needed beyond §3.3 is §4.9 with gap $\delta/2$ and the elementary eventual inequalities above. The proof takes the earlier rounds as given. It is a mathematical argument without formal verification.

