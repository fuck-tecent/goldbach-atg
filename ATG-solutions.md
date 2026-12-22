# Tensor prices and the bridge probe

**Answers to Q1–Q6 of the ATG question.** The two arithmetic encodings admit injective padded lifts at the stated prices. The root-degree bridge fails in the positive-rate, large-copy regime for a separate reason. Its dependence on the two non-filler letters is quadratic. Testing just three coefficients along the target already contradicts target separation.

These are mathematical proofs from the supplied definitions and calculus, without a Lean kernel check. Write $\pi_L(T)=\inf\{p:\mathrm{TP}(L,T,p)\}$, use $\log_2$ for prices and $\ln$ for natural logarithms, and write $\ell$ for geometric length. The assembler parameter $d$ need not be a length.

## 1. What faithfulness must mean

**Q1.** The assertions in the question’s §5.1 hold for finite, nonempty instance formats. A negative budget forbids every network. For $p<0$, choose $0<\varepsilon<-p$. Every sufficiently large positive power is then an empty sum, forcing $T=0$ by evaluation on a constant word. Conversely zero always qualifies, so $\pi_L(0)=-\infty$. Nonzero constants cost zero. The all-ones atom under the identity lift therefore needs exactly $B\ge0$ and $p\ge0$. The target assertions follow by induction on `IsTarget`, and the existence of a nonzero lifted entry forces some sign to be nonzero.

**Constant lift.** With the row constantly $i_0$ and signs equal to the diagonal indicator, the lift is $T(i_0)I_m$. The proposed $Y$ works, and every input costs at most $w$. Any integral base of admissible house with $a(i_0)=0$ costs $-\infty$ in every embedding. For a concrete negative base budget use $m=2$, $\ell=1$, $d=g=h=2$, $\theta=0$ and sufficiently large $B$. Then $w-g=-1$.

**Exact injectivity criterion.** For each raw letter $i$, require an $x$ with $\mathrm{row}(x)=i$ and $|\mathrm{sign}(x)|=1$. Such a position recovers the letter. If missing, the corresponding basis vector is killed. Surjectivity alone overlooks zero signs. The same criterion works at each nonzero Laurent parameter. It must hold on degree-zero positions to recover letters from the leading lift alone.

Injectivity prevents erasure. To ask for a saving intrinsic to an encoding, fix the format and lift or constrain their growth in advance. A fibre bound controls repetition. The application also needs separation by a supported polynomial, tested in §11. Under the stated `RobustPrice` hypothesis, properness of the cheap locus is automatic for entry targets.

## 2. Cuts that charge every supplying network

**Q2.** Assume $X$ is finite and nonempty. The map to the product of site quotients is injective by separation and surjective by glue, choosing one representative per site. Only finitely many sites can have nontrivial quotients, since any $k$ such sites would give at least $2^k$ indices. Group all data at a common site. For $R\subseteq\mathbb R^2$ let $r_R(T)$ be the matrix rank after grouping the data in $R$ against the rest. Take $T\ne0$.

### The factorization

Let $W$ supply $U$ on $L^n$. Set $c_W(R)=\sum_{e\text{ crossing }R}\log_2|A_e|$, where crossing means exactly one endpoint is inside. In the restriction sum the wire indicators identify the two endpoint labels on each edge. Fix the crossing labels $\lambda$. All remaining labels are internal to their respective sides. The local kernels factor by site, so summing the internal labels separately gives
$$
 U(x_R,x_{R^c})=\sum_\lambda u_\lambda(x_R)v_\lambda(x_{R^c}),
 \qquad r_R(U)\le 2^{c_W(R)}.
$$
Sites with no output data are included in those sums. This argument permits arbitrary auxiliary sites and arbitrary regions.

### Geometry and the passage to powers

For any positive measure $\mu$ on cuts with measurable separation events, assume
$$
 \int {\bf1}_{R\text{ separates }x,y}\,d\mu(R)\le \|x-y\|_2
 \quad\text{for all plane points }x,y .
$$
Integrating the preceding inequality yields the **single-supply** bound
$$
 \int\log_2 r_R(U)\,d\mu(R)\le\mathrm{cost}(W)\qquad(U\ne0).
$$
Equivalently, group cuts by their split $S$ of the output sites and sum with their masses $\lambda_S$, dropping trivial splits. These masses are finite by the pair condition.

For one nontrivial split $S\mid S^c$ of the output sites, let $\delta_S=\min_{x\in S,y\in S^c}\|x-y\|_2$. Use neighborhoods $\{z:\mathrm{dist}(z,S)<t\}$ with $0<t<\delta_S$ and Lebesgue measure. The distance function is 1-Lipschitz, so each edge pays for all its crossings. Every summand of a TP witness satisfies $\delta_S\log_2 r_S(U_i)\le(p+\varepsilon)n$ when nonzero. Rank subadditivity and multiplicativity give
$$
 r_S(T)^n\le 2^{\varepsilon n}2^{(p+\varepsilon)n/\delta_S},
 \qquad \boxed{\displaystyle \pi_L(T)\ge\max_S\delta_S\log_2 r_S(T)} .
$$
Use zero if there is no split. For a fixed split the mass $\delta_S$ is optimal by the closest pair. One cannot generally add these bounds. Different summands can carry the large ranks on different splits.

## 3. Exact prices on a wire and a straight chain

**A wire.** For two distinct sites distance $\ell$ apart and a nonzero matrix $M$, the bound just proved is sharp. A rank factorization supplies $M$ with one alphabet of size $\mathrm{rank}(M)$. Thus
$$
 \pi(M)=\ell\log_2\mathrm{rank}(M).
$$
Coincident sites cost zero for a nonzero tensor. At any real price $p$ and $\ell>0$, including the zero matrix, the criterion is $\mathrm{rank}(M)\le 2^{p/\ell}$. This avoids using any convention for $\log 0$.

### A formula allowing arbitrary short sums

Sort distinct collinear sites along their line. Write $\ell_j>0$ for the gaps, $S_j$ for the corresponding prefixes, and $W=\sum_j\ell_j>0$. For a nonzero tensor $U$ at these sites, including a block of copies, put
$$
 C(U)=\sum_j\ell_j\log_2 r_{S_j}(U).
$$
Then $C(U)$ is the **least cost of a single exact supply**. For the lower bound use the cuts perpendicular to the line, integrated over the gaps. Projected length is bounded by Euclidean length even for auxiliary edges. For the upper bound let $V_j$ be the column space of the prefix flattening on the prefix side. It lies in $V_{j-1}\otimes H_j$ where $H_j$ is the next local space. Indeed, contract the last factor against each basis covector to see the inclusion. Expand bases successively, starting with the empty prefix and ending with $U$. The coefficients are local kernels joined by wires of dimensions $\dim V_j=r_{S_j}(U)$. This also proves $\mathrm{Width}(\mathrm{supp},W)$ by copying a common label down the path, grouping repeated sites and ignoring unused ones.

The exact answer for TP is the following regularized expression using only finite-dimensional flattenings and decompositions. In the infimum all $U_i$ are nonzero and the sum is finite.
$$
 \boxed{\displaystyle
 \pi(T)=\inf_{\substack{k\ge1\\T^{\otimes k}=\sum_i U_i}}
 \frac{W}{k}\log_2\!\left(\sum_i 2^{C(U_i)/W}\right).}
$$
In particular the one-copy, one-term expression $C(T)$ is always an upper bound. The proof and a strict counterexample follow.

## 4. Why the regularization matters

**Proof of the formula.** By `TP.sum_sharp` each decomposition supplies the $k$-copy tensor for $P=W\log_2\sum_i 2^{C(U_i)/W}$. If $\mathrm{TP}(T^{\otimes k},P)$, then $\mathrm{TP}(T,P/k)$. Write $n=ak+b$, $0\le b<k$. Use the short supply for $a$ blocks with tolerance $k\varepsilon/2$ and a fixed finite supply for the remainder, regrouping locally. Both overheads fit for large $n$. Conversely a TP witness at $p$ gives a decomposition for every large $k$ with at most $2^{\varepsilon k}$ terms and $C(U_i)\le(p+\varepsilon)k$. The infimum is at most $p+(1+W)\varepsilon$. Let $\varepsilon$ tend to zero. The price endpoint itself qualifies by using half the desired tolerance to approximate the infimum.

### A useful simultaneous lower bound

Suppose the positive-mass splits from §2 can be oriented as nested or disjoint subsets. Normalize $T$ in Euclidean norm and let $H_S$ be the base-two entropy of its squared Schmidt coefficients across $S$. Then
$$
 \pi(T)\ge \sum_S\lambda_S H_S .
$$
In particular flat nonzero Schmidt spectra on all prefixes imply $\pi(T)=C(T)$. For a product of consecutive target wires each cut has a single crossing equality matrix, so its nonzero spectrum is flat. This explains exactly why the proposed formula works for that target.

**Proof.** If a TP price is strictly smaller, fix $\eta>0$ sufficiently small and then $\varepsilon<\eta/2$ so that every nonzero summand has some split with $\log_2 r_S(U_i)\le n(H_S-\eta)$, by the integrated single-supply bound. Assign each term to one such split. Each group sum has rank at most $2^{n(H_S-\eta/2)}$ there.

Process smaller sets first. Kill each current group by an orthogonal projection $Q_S$ onto the complement of its current column space on $S$, extended by identity. Earlier projections act on just one side of this split, so cannot have increased its rank. The product of projections kills $T^{\otimes n}$.

Yet $\|(I-Q_S)T^{\otimes n}\|^2=o(1)$. A projection of this rank captures at most the sum of that many largest squared Schmidt coefficients, by expanding in a Schmidt basis. In the product distribution the mass of probabilities above $2^{-n(H_S-\eta/4)}$ tends to zero by the law of large numbers applied to negative log probability. All other selected probabilities total at most $2^{-n\eta/4}$. Telescoping the product against the identity and using contractivity gives a contradiction. There are only finitely many splits.

## 5. Counterexamples and useful price certificates

### A straight three-site counterexample

Take sites $0,1,2$ on a line, consecutive alphabets of size three and orthonormal local bases $e_i,f_j,e_k$ of sizes $3,9,3$, respectively. Consider
$$
 T=\sum_{i=1}^2 e_i\otimes f_i\otimes e_0
   +\sum_{i=1}^2 e_0\otimes f_{i+2}\otimes e_i .
$$
Each half costs one bit times one unit of length. Sharing a binary choice at width two gives price at most $3$. Both prefix ranks equal three. On both cuts the normalized squared Schmidt coefficients are $(1/2,1/4,1/4)$ by orthogonality. Section 4 gives price at least $2(3/2)=3$. Hence
$$
 \pi(T)=3<2\log_2 3=C(T)=w .
$$
On a bent path there is another failure. A rank-two wire between the endpoints with a pure middle factor costs exactly the chord length. Supplying it directly is optimal because fixing the nonzero middle factor by local contraction recovers the endpoint wire. The prefix formula charges the path length.

### When directions are automatic

On a single target wire every matrix costs at most $w$, even after Laurent evaluation. More generally it suffices that a universal format or tree bound on the image be at most $w+d$. Equality $h=d$ also suffices. The inequality $d\le h$ alone is insufficient.

For example take four collinear sites $0,1,2,3$ with consecutive binary target wires and identity lift. Then $w=3$, local dimensions are $2,4,4,2$, and prefix ranks are at most $2,8,2$. Every tensor costs at most $5$. Pair the three bits on the left half bijectively with the three on the right by equality wires. This integral direction has flat spectra of ranks $2,8,2$, so costs exactly $5$. With $g=d=1$, $h=2$, $B=100$, $\theta=10^{-6}$, all hypotheses hold, including width at most three and $2d\theta+400\sqrt\theta=0.400002$. The direction fails at $w+d=4$.

The distance cap $100$ on a nontrivial wire follows by testing width on the endpoints. It caps $d$ only when $d$ is chosen as the length. In that case the exact maximal rate is $((\sqrt5-2)/2)^2$, about $0.013932$, so the first derivative needs at least $72$ copies.

## 6. General layouts and the meaning of a saving

**An exact finite-witness criterion.** Let $W>0$ be any valid width for the finite output support. Allow all exact networks $W_i$ supplying nonzero tensors $U_i$ on the $k$-copy layout. Then
$$
 \pi_L(T)=
 \inf_{\substack{k\ge1,\ T^{\otimes k}=\sum_i U_i\\ W_i\ \mathrm{supplies}\ U_i}}
 \frac{W}{k}\log_2\!\left(\sum_i 2^{\mathrm{cost}(W_i)/W}\right).
$$
The proof in §4 applies word for word with actual network costs. Every finite tensor has a finite supply, for instance by routing all indices to one site and applying the tensor there. Width passes to powers since the support cannot increase. For $T=0$ use the separate zero convention.

Thus $\pi_L(T)<w$ holds **if and only if** one finite block and finite sum have $\sum_i2^{\mathrm{cost}(W_i)/W}<2^{kw/W}$. This is an exact variational test. Finding a good decomposition can still be difficult.

**A general cut-only lower bound.** In the last infimum drop the networks and replace each cost by
$$
 C_*(U)=\sup_{\mu}\int\log_2 r_R(U)\,d\mu(R)
$$
over the geometric measures of §2. This gives a lower bound by the single-supply argument. It is exact on a straight chain. The supremum is **inside** the sum. The example in §5 rules out replacing the regularized expression by $C_*(T)$ in general.

**Practical sufficient conditions.** The basis argument in §3 works on a tree by rooting it and expanding each subtree column space in the local space times its children's column spaces. For disjoint children the required inclusions hold simultaneously by choosing a basis adapted to each child space. Thus any tree gives an upper bound $\sum_e\ell_e\log_2 r_e$. One may minimize over trees, add auxiliary vertices with trivial outputs, or use only a subset of edges. A decomposition into $R$ pure tensors costs at most $W\log_2 R$. This extends to border rank by `TP.of_mem_zcl`. Any strict improvement on $w$ certifies a saving.

For the target itself, induction using `tp_wire` and `tp_triple` gives $\pi(Y_{\rm lifted})\le w$. Under `RobustPrice` equality follows by taking $Z=Y_{\rm lifted}^{\otimes n}$, $D=0$, $u=0$, $v=1$, $h=0$ in the obstruction if any positive saving existed. This last general lower bound is conditional. The wire and straight-chain target prices above are unconditional.

## 7. A padded wire for the root-degree atom

**Q3.** Here and in §8 take sites $(0,0),(100,0)$, alphabet size $m$, $X=A^2$, and all signs $+1$. Use
$$
 \ell=d=g=h=100,\qquad \theta=1/100,\qquad w=100\log_2 m,
$$
$$
 B=\max\{100,\lceil\log_2\max(m^2,|I|,N^2)\rceil\}.
$$
Take $N$ to bound the positive prime labels, enlarging the house term if needed. Width is $100$ and the rate left side is $2+40=42\le50$. The sizes and houses fit, including $N^{1/r}+1\le N^2$ for $N\ge4$. Every matrix costs at most $w$, so the expensive bound holds. A base is cheap precisely at rank at most $m/2$, in addition to integrality and house. All Laurent degrees may be zero.

### Placement and exact ranks

Denote the unit letter by $u$. Suppose $P$ is nonempty with all $p>1$. Choose
$$
 m=\max\{2(|Q|+2),\,|P|+1\}.
$$
Use each $q$ once on the diagonal and $u$ everywhere else on it. In the off-diagonal part of row one use each $p$ at least once, filling spare places with a fixed $p_0$. Use $p_0$ in all other off-diagonal positions. Every letter is read. With $Y_Q=Y_u=1$ and $Y_P=0$, the lifted target is the identity.

For a conjugate base the matrix is $J+\mathrm{diag}(\delta)$, with $J$ all ones and $\delta_q=\sigma(q^{1/r})-2$ at the assigned positions, zero elsewhere. A padding column gives the all-ones vector. Subtracting it from the other columns gives precisely the nonzero coordinate directions at the exceptional positions. An equality $\sigma(q^{1/r})=2$ is possible exactly for $q=2^r$ because the chosen radical is positive and $2$ is rational. Thus
$$
 \pi(Ea_r)=100\log_2\!\left(1+\#\{q\in Q:q\ne 2^r\}\right)\le w-g .
$$
For the direction, rows two through $m$ are a common nonzero scalar times the corresponding rows of $J-I_m$. Their common right kernel consists of multiples of $(2-m,1,\ldots,1)$. Row one pairs nontrivially with it since its off-diagonal entries have positive sum at the real embedding. The sum stays nonzero under every embedding. The rank is $m$ and the price is $w$.

## 8. A padded wire for the prime-power atom

Use the common parameters of §7 on the raw index set
$$
 I=\mathrm{Chars}(N)\times\{0,\ldots,N\}\times\{\mathrm{base},\mathrm{dir}\}.
$$
The base $a$ is $A_\chi(r)$ on its own tag and zero on the other. The direction $b$ is $\overline{B_\chi(s)}$ on its own tag and zero elsewhere. Put $S=\mathrm{supp}(a)$, $D_b=\mathrm{supp}(b)$, $k=|S|$, $l=|D_b|$. These supports are disjoint and unchanged by embeddings. Choose two distinct common zeros $z_0,z_1$, for example the two tags at argument zero for the principal character.

**Explicit placement.** Take $m=\max\{2,2k,|I|+1\}$. Put each member of $S$ once on the diagonal and $z_0$ in all remaining diagonal positions. Put the $l$ direction labels in positions $(j,j+1)$ for $1\le j\le l$. Assign every still unread letter once in a free off-diagonal position and fill the rest with $z_1$. There are enough positions since $m-1\ge|I|$. Set $Y=1$ on $S\cup\{z_0\}$ and zero elsewhere.

The lift is injective and the target is the identity. The given arithmetic estimates imply house at most $N(N+1)/2$ for the base and one for the direction. The lifted base is diagonal with exactly $k$ nonzero positions. The lifted direction is a weighted partial permutation matrix of rank $l$. In all conjugates the prices are
$$
 \pi(Ea)=100\log_2 k\le w-g,\qquad
 \pi(Eb)=100\log_2 l\le w ,
$$
where a zero rank means price $-\infty$. In particular the construction also covers an empty Type-II range.

### Which details of the proposed construction matter?

The original alphabet inequalities alone do not guarantee room for all letters. With sign $+1$ the root version needs $1\le |P|\le m(m-1)$ for its stated off-diagonal rule. In the diagonal prime-power version one needs a spare diagonal place if a padding zero is to be read, and enough other zero letters to fill the off-diagonal positions with target value zero. At least one such letter and at most $m(m-1)$ are needed for that rule. One cannot reuse a letter with $Y=1$ in a positive-sign off-diagonal position. The choices above meet all these requirements. Arbitrary cycling would leave the exact direction rank unspecified.

## 9. Why TP is invariant under conjugation

**Q5.** The invariance holds for every finite layout in the question, regardless of whether a character permutation acts locally.

**Transport of witnesses.** Extend an embedding of the algebraic numbers into $\mathbb C$ to a field automorphism $\tau$ of $\mathbb C$ by fixing a transcendence basis and extending to the algebraic closure. Its image on the algebraic numbers is all of $\overline{\mathbb Q}$, since it permutes the roots of every rational polynomial. Apply $\tau$ to the scalar and all local functions in a restriction. The wire entries are fixed and the finite sums and products commute with $\tau$. The network, its real cost, summand count and real budget comparisons are kept unchanged. Applying the inverse proves
$$
 \mathrm{TP}(L,T,p)\ \Longleftrightarrow\ \mathrm{TP}(L,\tau T,p).
$$
This proof uses exact witnesses. No continuity of the field automorphism is needed. Integral signs commute with it. Thus for entry lifts one embedding suffices for price. Purity, each flattening rank, tensor rank, zeros, and the number of distinct coordinate values are invariant by the same argument or by minors. Absolute values need a separate house check.

### Characters and the correct exponent for their values

Use the exponent $e$ of $(\mathbb Z/N)^\times$, or $\mathrm{ord}(\chi)$ for one character. All character values belong to $\mathbb Q(\zeta_e)$. The automorphisms are indexed by $k\in(\mathbb Z/e)^\times$ and act by
$$
 (A_\chi,B_\chi,\overline{B_\chi})\longmapsto
 (A_{\chi^k},B_{\chi^k},\overline{B_{\chi^k}}).
$$
Here take positive representatives and preserve the zeros on nonunits. This follows term by term from integer weights and inversion of nonzero character values. The orbit consists of those images, with coincidences removed. A vector indexed by all characters undergoes one simultaneous permutation.

In general the modulus $N$ in the question is wrong. Modulo $10$ the unit $3$ generates a group of order four. A character can send it to $i$, which is absent from $\mathbb Q(\zeta_{10})$. Adjoining $i$ yields $\mathbb Q(\zeta_{20})$ of degree eight instead of four. Even the representatives $1,11$ of the same class modulo $10$ act differently on $i$. The price argument above works whether or not the permutation respects the lift.

## 10. Joint radical orbits and Laurent parameters

**Radicals.** Write $\alpha_j=c_j^{1/r}>0$ for the radicals actually used, $K=\mathbb Q(\zeta_r)$ and $F=K(\alpha_1,\ldots,\alpha_s)$. An embedding sends $\alpha_j-1$ to $\zeta_r^{k_j}\alpha_j-1$. For an individual prime $c_j$, all $r$ choices occur by Eisenstein. A perfect power may have fewer conjugates. For the full vector the phases have to respect shared radicals and multiplicative relations.

Here is an exact orbit test. For $v\in(\mathbb Z/r)^s$ let $\alpha^v=\prod_j\alpha_j^{v_j}$ using integer representatives. Fix $\sigma_b$ on $K$ with $\zeta_r\mapsto\zeta_r^b$. A phase vector $k$ occurs above it exactly when
$$
 \zeta_r^{k\cdot v}=\sigma_b(\alpha^v)/\alpha^v
 \quad\text{for every }v\text{ with }\alpha^v\in K .
$$
Changing representatives multiplies $\alpha^v$ by a rational factor. For the proof, $F$ is a splitting field. The phase subgroup $G$ over $K$ has annihilator exactly the displayed set of $v$, by the fixed-field property. Its double annihilator is $G$, by finite character orthogonality. Subtracting the phases of one extension of $\sigma_b$ therefore proves sufficiency. Take the union over $b$. For $r=1$ the orbit is trivial.

### Evaluation at one parameter

Applying $\tau$ sends the lift at $t$ to the conjugate lift at $\tau(t)$. Hence **uniform** Laurent price is invariant, as is evaluation at $1$. A fixed algebraic parameter moved by $\tau$ need not enjoy this property. For instance, at fixed $t=i$ the matrix $\left(\begin{smallmatrix}1&t\alpha\\1&1\end{smallmatrix}\right)$ has rank one for $\alpha=-i$ and rank two for $\alpha=i$. Use separate raw letters at the four positions and the identity as target.

For example use a binary wire of length one, $d=g=h=1$, $B=100$, $\theta=10^{-6}$. Read $x$ on the diagonal and $y$ off it, with degree one only at the upper right. Take $Y=(1,0)$ so both the leading and evaluated targets are identities. For raw input $(1,1)$ the matrix is
$$
 \begin{pmatrix}1&t\\1&1\end{pmatrix}.
$$
It costs zero at $1$ and one at every other nonzero $t$. The uniform test is stronger. Site-additive degrees give equivalence by invertible local scalings. For algebraic inputs testing one transcendental parameter also suffices. Automorphisms fixing $\overline{\mathbb Q}$ move it to every transcendental value, and closedness extends the bound to all nonzero values.

## 11. The cheap locus and the support test

**Q4.** Let $V_p$ be the inverse image of the TP sublevel under the lift, intersecting over every $t\ne0$ for a Laurent lift. This is a Zariski-closed cone by the supplied calculus. The arithmetic locus is exactly
$$
 V_p\cap\{a\in\overline{\mathbb Q}^{\,I}:a_i\text{ integral and }
                    \max_\sigma|\sigma a_i|\le 2^B\text{ for every } i\}.
$$
Sections 9–10 justify the single complex price test. On a wire $V_p$ is given by vanishing of the minors of size $\lfloor2^{p/\ell}\rfloor+1$. In the uniform Laurent case set every Laurent coefficient of these minors to zero. On a straight chain §3 gives the general criterion. A proper $V_p$ has empty Euclidean interior, since a polynomial zero on an open set is identically zero. The arithmetic intersection need not itself be a complex variety.

### An exact linear-algebra test

Fix a set $\Omega\subseteq I^n$ of allowed words, $s=\lfloor\theta n\rfloor$, and restrict all vectors to $\Omega$. Let $\mathcal V$ be the complex span of
$$
 \mathrm{splitPower}(n,j,a,b)|_\Omega,\qquad
 a\in\mathrm{cheapBase},\quad b\in\mathrm{cheapDir},\quad 0\le j\le s .
$$
A supported integral functional with all the pair vanishings and $F(Y)\ne0$ exists, ignoring coefficient size, exactly when
$$
 Y^{\otimes n}|_\Omega\notin\mathcal V.
$$
Necessity is immediate. For sufficiency the annihilator has an algebraic vector separating the target, by solving a finite basis of the equations. Normalize the pairing to one. All Galois conjugates still solve the system because the generator family is invariant. Average over a finite Galois field containing the coefficients and clear denominators. This gives an integral separator.

With the size bound one must also find such a vector in the specified integer box. For the stronger `Probe` interface in the question’s §3 use the span of all its required symmetric arithmetic tests instead. For the full complex `cheapSpan` the same argument uses invariance under all automorphisms of $\mathbb C$ and uniqueness of reduced row echelon form, whose entries are then rational. Prescribing a particular incidence matrix requires testing its actual pairing, not merely the existence of some separator.

## 12. What the padded families force

Set $F(z)=\sum_i f(i)\prod_{k=1}^n z_{i_k}$. This is homogeneous of degree $n$ and can contain powers of one coordinate. Only the sums of $f$ over words with the same multiset enter. For the stated bridge support put $x=z_Q$, $y=z_P$ and write $u$ also for the unit coordinate. Then
$$
 F(z)=u^{n-2} x^{\mathsf T} M y ,
 \qquad M_{qp}=\sum_{\mathrm{words\ with\ multiset}\ \{q,p,u^{n-2}\}} f(i).
$$
If the same coefficient is used at every ordering, multiply it by $n(n-1)$. This factor also applies to the first-derivative readout in §4 of the question.

**Interpolation.** The direction zero is admissible, so order zero forces $F$ to vanish on the arithmetic base set. Roots of unity supply arbitrarily large grids of admissible letters. Vanishing on $n+1$ distinct values in each free variable forces the restricted polynomial to be zero by successive univariate interpolation. This proves the grid obstruction and justifies passing from the bounded-house slices below to polynomial identities. On a wire the direction set likewise contains such grids in all coordinates. Vanishing through $s$ is then equivalent to all partial derivatives of total order at most $s$ vanishing at the tested bases, by expanding in the direction variables.

**Root padding.** With $y=\mathbf1$ and $u=1$ one may vary all $x$ among roots of unity. The rank stays at most $|Q|+1$. For each multiset of $Q$ letters the sum over all words with exactly that $Q$ part must vanish. For the bridge this says $M\mathbf1=0$. If $s\ge1$, varying a single $P$ direction gives $x^{\mathsf T}Me_p=0$ for all such $x$, hence $M=0$. Already the particular padded target has $Y_P=0$, so every bridge fails $F(Y)\ne0$ even at order zero.

**Prime-power padding.** On the coordinate subspace supported on $S$ from §8 the rank is at most $k$. Each multiset entirely in $S$ has zero permutation sum. At order $s$ the same is true for each multiset with at most $s$ letters outside $S$, counted with repetition. Differentiate in those letters and restrict to the subspace. On this subspace every word with an outside letter disappears at order zero.

**Shorter multisets.** To sum over words with a prescribed $S$ part of size less than $n$, set every outside coordinate to one. The matrix becomes $J$ plus $k$ diagonal corrections, so this second slice proves the proposed sums when $k+1\le m/2$, as in §8. Without this slack the assertion can fail. If $m=2k$, the principal minor on the $k$ active positions and one spare vanishes on every cheap base but restricts on this slice to $\prod_{i\in S}(z_i-1)$. It separates the target and its constant term disproves the empty-part sum. Such sizes occur at $N=64$, $U=2$. For each of the 32 characters, $r=7,9$ receive just the nonzero contribution from $m_{\rm arith}=3$, so $k\ge64$ and the off-diagonal capacity suffices.

## 13. A bridge obstruction independent of padding

**Theorem.** In any entry-lift instance, suppose a cheap base $a$ has $a_u\ne0$ and the allowed words have one $Q$ letter, one $P$ letter and $n-2$ copies of $u$. If $\lfloor\theta n\rfloor\ge2$, there is no supported functional satisfying the conclusion of `Multiplicity.lift`. The same holds with any homogeneous quadratic in place of the bilinear form.

**Proof.** The target direction $Y$ costs at most $w$. Its actively read coordinates are $0,\pm1$ by the target entries. If other coordinates exceed the house bound, vary those invisible entries over roots of unity. The lifted direction is unchanged, so interpolation gives the required vanishings at the original $Y$ too. Write $F=u^{n-2}R$ with $R$ homogeneous quadratic. Then
$$
 F(a+tY)=(a_u+tY_u)^{n-2}
 \bigl(R(a)+t\,D_YR(a)+t^2 R(Y)\bigr).
$$
The first factor is a unit at zero. Vanishing through order two forces $R(Y)=0$, contradicting $F(Y)\ne0$. The argument only needs one cheap base nonzero at the filler. In both padded constructions the all-ones raw vector has rank one after lifting, so this also rules out such a bridge even if the selected prime-power base vanishes at the filler. For a Laurent lift it suffices that the target direction qualify uniformly. A leading-target condition alone does not assert this.

### Two stronger conclusions

**Distinct prime labels.** For $r\ge2$ and $Q$ distinct primes, order one already suffices at the root-degree base. The numbers $1$ and $q^{1/r}-1$ are linearly independent over $\mathbb Q$. Indeed, over $K=\mathbb Q(\zeta_r)$ the radicals have distinct nontrivial characters of the phase subgroup in §10. Neither a radical nor a ratio of two lies in $K$. For $r=2$ this is irrationality. For $r>2$ the relevant polynomial $X^r-q$ or $q'X^r-q$ is Eisenstein at $q$. Its positive root generates a real field missing nonreal conjugates, whereas every subfield of the abelian extension $K$ is normal. Eigenvectors of distinct characters are independent by character averaging. Now order zero and one imply
$$
 a_Q^{\mathsf T} M Y_P+Y_Q^{\mathsf T}M\mathbf1=0 .
$$
Independence gives $M Y_P=0$, which again kills the target.

**Fixed number of other letters.** The same unit-factor argument works for $F=u^{n-c}R_c$ with $R_c$ homogeneous of degree $c$ once $s\ge c$. In particular the obstruction persists for every fixed positive rate and all sufficiently large $n$.

## 14. The stronger symmetric test and low orders

### What a full probe must kill

Under the probe interface of the question’s §3 even the **first-derivative regime** $\theta n\ge1$ rules out this root bridge for entry lifts. Consider $j=0,1,2$ and use the target direction, with invisible letters interpolated as before. The split tensor is symmetric and integral with house at most $2^{Bn}\binom nj\le2^{(B+1)n}$. Each word in its lift costs at most $nw-(n-j)g$. The width rule gives the total price bound
$$
 nw-(n-j)g+100\log_2\binom nj\le n(w-g/2).
$$
Indeed the rate and $d\ge g$ give $(n/2-2)g\ge400\sqrt n$, and $100\log_2\binom nj\le200\log_2 n\le400\sqrt n$. Thus all three coefficients are tested, even if only the first two were promised by the pair conclusion. Section 13 applies.

More generally if the target direction has a uniform bound $w+h$ and bounded house, the extra cost is at most $j(g+h)+100\log_2\binom nj$ above $n(w-g)$. For fixed $j$ it fits the $ng/2$ slack eventually, even at rate zero. Fixed larger target house also fits eventually for these fixed $j$, since the extra factor is only a constant times $n^j$. This covers a Laurent setting with the corresponding uniform expensive bound.

### Why the order qualification matters

For the pair conclusion alone, a faithful root example exists at order zero for any $r$ with nonempty $Q$ and at least two $P$ labels $y_1,y_2$. Take a wire as in §7 and form a large $L\times L$ diagonal block with diagonal $y_1$ and off-diagonal $y_2$. Put each other letter once on the remaining $k=|I|-2$ singleton blocks and use zero signs between blocks. Set $Y_{y_2}=0$ and all other target entries to one. Choose $L=k+4$, $m=L+k$. At the base the rank is at most $1+k\le m/2$. If $y_1\ne y_2$ the large block alone has rank at least $L-1>m/2$. Thus every cheap base has $y_1=y_2$ and $u^{n-2}x_q(y_1-y_2)$ works at order zero. Take $\theta=0$ for all $n\ge2$. This example concerns the pair constraints only.

## 15. Two boundary examples for bridge support

**Order one can occur for the pair conditions.** Let $r=1$, $Q=\{2,3\}$, $P=\{5,7\}$ and write the raw coordinates as $(x_1,x_2,y,z,u)$. Use §7 parameters with $m=38$, $n=100$. Form four diagonal blocks, using zero signs elsewhere. The first two are size eight with respective constant diagonals $x_1,y$ and common off-diagonal $z$. The third is $x_2 I_{10}+z A$ where $A$ is the adjacency matrix on the ten edges of the complete graph on five vertices, adjacent when sharing a vertex. The fourth is $u I_{12}$. All entries are permitted signed reads. Take $Y=(1,1,1,0,1)$. Its lift is the identity.

For the unsigned vertex-edge incidence matrix $C$, $CC^{\mathsf T}=3I_5+J_5$ and $C^{\mathsf T}C=2I_{10}+A$. Thus $A$ has eigenvalues $6,1,-2$ with multiplicities $1,4,5$. If $u\ne0$ the first three blocks together have rank budget $19-12=7$. For $z\ne0$ their minimal ranks are $1,1,5$, attained only at $x_1=y=z$, $x_2=2z$. For $z=0$ the same equations are forced because any nonzero block would have rank at least eight.

The root base $(1,2,1,1,1)$ therefore has rank $19$. Every cheap base kills both linear factors of
$$
 F=u^{n-2}(2x_1-x_2)(y-z)
$$
or has $u=0$. Thus $F$ vanishes through order one in every direction, and $F(Y)=1$. One ordering per monomial uses coefficients of size at most two. This fits $s=1$ and illustrates the distinction in §14. It gives no nonzero first derivative at the cheap base.

**A zero filler changes the answer.** In the prime-power raw format choose a common zero $u$ and distinct other labels $q,p$. Read $u$ on $L$ diagonal positions and each remaining letter once on the diagonal, all other signs zero. Take $Y=\mathbf1$, $m=L+|I|-1$ and $L>m/\sqrt2$. With §7 parameters the base is cheap and every cheap base has $u=0$. The monomial $u^{n-2}x_q y_p$ separates $Y$ for all large $n$. Even a full symmetric test with a nonzero entry at that word would have diagonal rank at least $L^{n-2}>(m/\sqrt2)^n$ eventually. The rank threshold here is $2^{n(w-g/2)/100}$. Thus the single-word functional also annihilates every such symmetric test. This formal bridge loses the intended derivative because its filler vanishes.

## 16. Proximity at the chosen place

**Q6.** Specify the actual point $a_G$, direction $b$, and an embedding. Seek an integral base $a_0$ of the required house in $V_{w-g}$, with $e=a_G-a_0$ and $\|e\|_\infty\le\exp(H-P)$ at that embedding. The local estimate in the question additionally needs vanishing through $\theta'n$ at $a_0$ in **every** direction $b+t e$ covered by its hypothesis. A single admissible $b$ does not imply that. On a wire all directions follow by interpolation in the direction coordinates. More generally, for each $j$ it suffices to know the vanishing at $j+1$ distinct parameters since the coefficient is polynomial of degree at most $j$ in $t$.

### A necessary degree and budget test

Assume both points are integral of house at most $2^B$. For each nonzero coordinate difference $e_i$ let $d_i=[\mathbb Q(e_i):\mathbb Q]$. Its norm has absolute value at least one, and the other $d_i-1$ conjugates have modulus at most $2^{B+1}$. Therefore
$$
 2^{-(B+1)(d_i-1)}\le |e_i|\le e^{H-P},
 \qquad P\le H+(B+1)(d_i-1)\ln 2 .
$$
For $\Delta=\theta'-\theta>0$ and $C=D+F+4+H$ in the proposed budget, where $F$ here denotes the coefficient bound, a necessary condition when $e\ne0$ is
$$
 \frac C\Delta\le P\le
 H+(B+1)\bigl(\min_{e_i\ne0}d_i-1\bigr)\ln 2 .
$$
Equivalently each such degree must be at least $1+(C/\Delta-H)/((B+1)\ln 2)$. Use $c(D+F+4)+H$ instead for the stated local estimate with factor $c$, and strict inequality for exponential decay. All-zero error removes this norm restriction. A nonzero rational integral error requires $P\le H$.

For the character format a common cyclotomic field bounds $d_i$ by $\varphi(e_{\rm char})$ if both points lie in it, with $e_{\rm char}$ the character exponent. A common radical splitting field likewise gives a degree cap. A house bound alone gives none. The norm argument does not cover a point with logarithmic weights unless integrality of the actual differences is established.

## 17. Can the padded lift meet the budget?

**Fixed point.** If $a_G\notin V_{w-g}$, closedness gives a positive distance to this fixed set. On either padded wire let $M_G=E a_G$ and $R=\lfloor m/2\rfloor$. Every admissible approximation satisfies
$$
 s_{R+1}(M_G)\le\|M_G-Ea_0\|_{\rm op}
 \le\|M_G-Ea_0\|_{\rm Frob}\le m\exp(H-P).
$$
Here $s_j$ denotes descending singular values. For the first inequality intersect the span of the first $R+1$ right singular vectors with the kernel of the rank-at-most-$R$ approximant. A positive $s_{R+1}$ forces $P\le H+\ln(m/s_{R+1})$. For $a_G=Y$ this is $P\le H+\ln m$. The quoted `PairVanishes.far` is a separate exclusion when its target, direction and strict budget hypotheses hold. Neither argument transfers automatically to a different readout point.

**Moving points.** Thinness and the grid obstruction alone give no uniform separation. In either padded construction use the specified $a_0$ and take $a_G=a_0+(\zeta_M-1)Y$, where $\zeta_M=\exp(2\pi i/M)$. The perturbation has house at most two, and the §7 choice leaves ample room. Its chosen-place size is at most $2\pi/M$. The lifted determinant is a monic polynomial in $\zeta_M-1$, so all sufficiently large $M$ give full rank. Thus even noncheap integral points can approach $a_0$ to arbitrary prescribed precision if the degree is free.

For a concrete pair probe with unrestricted support on these wires write $n=km+b$, $0\le b<m$, and use
$$
 F_n(z)=\det(Ez)^k\,z_i^b,\qquad Y_i=1 .
$$
Each determinant vanishes to order at least $m-R$ on the rank locus by column expansion. This gives order at least $k(m-R)>n/100$ eventually, in all directions, and $F_n(Y)=1$. Coefficients per chosen representative word are at most $(m!)^k\le m^n$, within the assembler bound. Thus for fixed positive rate slack and finite budget constants one can meet the proximity and pair conditions on the moving examples by choosing $M$ large.

**Application verdict.** The question supplies no coordinates for a fixed $a_G$ or numerical budget for that point. The moving examples make no claim about it. For the specified root bridge, target separation already fails in the intended regime, independently of the error size. For a different prime-power support, its actual words, filler values and projected target are essential inputs to §11.
