# A divisor threshold with the prime labels fixed

**Item 173, second round  /  T-nogo  /  Partial resolution of §6.2(6)**

The sharp exponent for the number of divisor indices needed to control variation of the tested sector is $2/5$ in the interface below. This holds even if the multiplier is known exactly outside a set of $O(X/\log^2 X)$ composite labels, and many more individual values can be read inside it. The obstruction comes from the two cutoffs in a truncated convolution. It persists when every prime power, including every prime, is fixed.

## 1. The sector and the information available

Throughout, § numbers refer to the supplied problem. Fix an even integer $N$ in $(X,2X]$ and set $L=\log X$, $Z=X^{1/5}$ and $U=\lfloor N^{1/5}\rfloor$. Use precisely the array $b$, score, normalization, placements and fixed trivial-valuation price $p$ in §3. In particular

$$
 P_p(b)=\log(\|F_B\|_2/\|F\|_2)\le-\log 2,\qquad
 \mathcal L_h(u)=\sum_{z\in B^h}u(z)\prod_{i=1}^h F(z_i)G(z_i).
$$

Here $G(k)=\Lambda(N-k)$ on the units $1\le k<N/2$, $B=\operatorname{supp}G$ there, and $F=\mu_{>U}*1*\Lambda_{>U}$, with $*$ denoting Dirichlet convolution. This functional pairs $u$ with the sector at $h e_B$ divided by $\varphi(N)^h$. Thus $\mathcal L_h(1)=(T^\times(N))^h$. All information about the actual array, including its signs, is available. Only the final comparison's dependence on an auxiliary multiplier is restricted.

**The comparison.** Fix $0<\eta<1$, integers $s\ge2$, $C\ge1$, and $A>2$, $H>0$. Use $M=\lceil L^C\rceil$, $D=\lfloor X\exp(-L^\eta)\rfloor$, $Y_d=\lfloor X/d\rfloor$, and any lists of §4.5 fixed before $N$ for all $d\le D$. For a set $\mathcal D\subseteq[1,D]$ of integers, retain the exact moments (1) and the box conditions (2)–(3) of §4.5 with the sum in (3) over $\mathcal D^J$. We use the following conventions.

- In each coordinate with the others fixed, the sum of $v$ times $G^b$ vanishes on each residue class modulo each $m\le M$ and in each cell $I_j$, simultaneously for $0\le b\le C$. The cells divide $\log(2(N-k)/N)/\log2$ into $M$ equal right-closed intervals.
- For every nonempty $J\subseteq[h]$, fix all other coordinates. Set $z_i=d_it_i$ on $J$ and $\mathcal B_{\mathbf d}=\prod_{i\in J}[1,Y_{d_i}]$ on the integer lattice. Each list has at most $M$ functions on $[1,2X]\cap\mathbb Z$, including $1$, of modulus at most $M$. Write $f_{\mathbf d,\psi}(\mathbf t)=v(z)\prod_{i\in J}G(z_i)\psi_i(N-z_i)$, zero outside the box or off $B^h$. Require

$$
 \sum_{\mathbf d\in\mathcal D^J}|\mathcal B_{\mathbf d}|
 \prod_{i\in J}\tau(d_i)^C\ \max_{\psi_i\text{ on list }d_i}
 \|f_{\mathbf d,\psi}\|_{s,\mathcal B_{\mathbf d}}
 \le (NL^{-A})^{|J|}.
$$

The $2^s$-th power of the norm is the sum of the alternating conjugated products over all integer $s$-cubes, divided by the box cardinality to the power $s+1$.

The final bound on the all-ones input must be valid for all $u=1+\kappa v$, $0<\kappa\le1$, where $v$ is real, $|v|\le1$, satisfies those constraints and vanishes outside $(\mathcal S_N\setminus E)^h$. Here $E$ is a set of additional labels read exactly. Using prime intervals for $P_-,P_+,Q$, set

$$
\begin{aligned}
 P_-&=(0.7Z,0.8Z],\quad P_+=(1.3Z,1.6Z],\quad P=P_-\cup P_+,\\
 Q&=(X^{0.19},X^{0.21}]\setminus P,\qquad
 \mathcal B_0=\{n:\exists\,p\in P,\ q\in Q,\ pq\mid n\},\\
 \mathcal S_N&=\{k\in B:N-k\ \text{prime},\ k\in\mathcal B_0\}.
\end{aligned}
$$

Every word with even one coordinate outside $\mathcal S_N\setminus E$ has multiplier exactly one. Neither a prime power $k$ nor a reflected proper prime power can lie in $\mathcal S_N$.

<!-- break -->

## 2. Theorem (T-nogo) and its scope

Fix $0<\omega<1/100$. Grant the comparison the following divisor indices for free with $\log_X d=(\log d)/L$.

$$
\mathcal D_0=\{1\le d\le D:d\notin\mathcal B_0,\ 
 |\log_X d-3/5|>\omega,\ |\log_X d-4/5|>\omega\}.
$$

**Theorem.** Fix $0<\delta<2/5$. There is an integer $K=K(s,C,A)$ such that, outside $O(XL^{-H})$ even targets in $(X,2X]$, the following lower bound holds simultaneously for all $h\ge1$, $0<\kappa\le1$, $|E|\le XL^{-K}$ and all $\mathcal D\subseteq[1,D]$ satisfying $|\mathcal D\setminus\mathcal D_0|\le X^{2/5-\delta}$.

$$
 \boxed{\quad \sup_{v}|\mathcal L_h(1+\kappa v)|^{1/h}
 \ \ge\ c_{\delta,\omega}\,\kappa^{1/h}N .\quad} \tag{4}
$$

The supremum uses the comparison defined above. In fact there is one admissible one-copy $v_1$ for each $N,E,\mathcal D$ with $|\mathcal L_1(v_1)|\ge c_{\delta,\omega}N$, and the two signs of $v_1^{\otimes h}$ suffice. Also $|\mathcal S_N|\ll X/L^2$ for every target.

**Sharpness for variation.** On every sufficiently large target, if $[1,U^2]\subseteq\mathcal D$, each admissible $v$ satisfies

$$
 |\mathcal L_h(v)|^{1/h}\ll_s NL^{2-A}. \tag{5}
$$

The upper bound uses only vanishing when any coordinate is a prime power, and (3) for $J=[h]$ with twist $1$. Adding the missing indices through $U^2$ costs $O(X^{2/5}/L)$ with the free information above. Even starting with no free indices, $U^2$ suffice. Thus the exponent is sharp with or without $\mathcal D_0$. The constants in (4) need not stay positive as $\delta$ decreases to zero.

**Quantifiers.** Take $X\ge\max(\exp(10^{40}),X_0(\eta,s,C,A,H,\omega,\delta))$. Constants and the ineffective starting point are uniform over allowed lists. The exceptional set can depend on the lists. No blocking or additional price is used. The proof concerns only the final comparison. It permits arbitrary computation and side information independent of the auxiliary multiplier, and target-dependent choices of the additional indices and labels. The comparison knows the upper budget in (3). Reading the actual value of its left side is outside the interface.

**Why this differs from O11.** With all divisor indices, the one-copy identity in §4.5 already rules out an order-$N$ perturbation vanishing on the primes. Here it is possible to fix almost all labels and retain almost all indices by count, yet lose control if the wrong indices are omitted. Indeed $\sum_{p\in P}1/p\ll 1/L$, $\sum_{q\in Q}1/q\ll1$. Hence $|\mathcal B_0\cap[1,y]|\ll y/L$, and the two intervals omitted from $\mathcal D_0$ have $O(X^{4/5+\omega})$ integers in total. Both intervals lie above $U^2$. Also $U^2\le D$ eventually for every fixed $\eta<1$.

**How the construction works.** Select a prime $p$ just below or above $U$ and another prime $q$ in a wider range straddling $U$. Give opposite weights to the two sides of each cutoff. On a slice $k=dt$ there is a cancellation in the free variable $t$ unless $d$ itself contains both primes. The two omitted intervals are where the range of $t$ can just accommodate one prime or their product. On a slice containing both primes, the truncation in $F$ keeps a contribution from $p,q\le U$ of one sign. There are enough such slices that the contribution survives division by $N$.

The proof first isolates these contributions with the same divisor expansion that gives (5). It then removes every extra large divisor slice requested by the comparison, and repairs the small-modulus moments on the remaining labels. These last operations are uniform over the requests.

<!-- break -->

## 3. The upper bound and the choice of witness

**Proof of (5).** Expanding the two truncations, using $\mu*1=\mathbf1_{\{1\}}$ and $1*\Lambda=\log$, gives

$$
 F(k)=\Lambda_{>U}(k)-
 \sum_{\substack{a\le U\\a\mid k}}\mu(a)\log(k/a)
 +\sum_{\substack{a,b\le U\\ ab\mid k}}\mu(a)\Lambda(b). \tag{6}
$$

The first term vanishes in the pairing because of the restriction on $v$. For the others group terms by $d=a$ or $d=ab$. At $k=dt$ the resulting coefficient is

$$
 c_d(t)=-\mathbf1_{d\le U}\mu(d)\log t+
 \sum_{\substack{ab=d\\a,b\le U}}\mu(a)\Lambda(b).
$$

On $[1,Y_d]$ its supremum plus total variation is $O(L\tau(d))$. On a cyclic group of size between $4Y_d$ and $8Y_d$ its zero extension has normalized Fourier coefficients of $\ell^1$ norm $O(L^2\tau(d))$. This follows by summation by parts against a character, giving decay as the reciprocal of the least absolute nonzero frequency index.

On a product of such groups a Fourier coefficient is bounded by the $U^s$ norm by repeated Cauchy–Schwarz. For a function supported in the box the group cube sum counts exactly the integer cubes, since wrapped parallelogram identities between box entries lift to integer equalities. Changing normalizations costs at most $O_s(1)^h$ in the bound for a box average. Consequently expanding (6) in every coordinate and taking absolute values after summing over $\mathbf t$ bounds $|\mathcal L_h(v)|$ by

$$
 (C_s L^2)^h
 \sum_{\mathbf d\in[1,U^2]^h} |\mathcal B_{\mathbf d}|
 \prod_i\tau(d_i)\,
 \|f_{\mathbf d,1}\|_{s,\mathcal B_{\mathbf d}}
 \le (C_s NL^{2-A})^h .
$$

Here $f_{\mathbf d,1}(\mathbf t)=v(d_1t_1,\ldots,d_ht_h)\prod_iG(d_it_i)$ with zero extension. This proves (5). In particular, for arbitrary separate functions $g_d$ on $[1,Y_d]$ the same argument gives

$$
 \left|\sum_{d\le U^2}\sum_{t\le Y_d}c_d(t)g_d(t)\right|
 \le C_sL^2\sum_{d\le U^2}Y_d\tau(d)\|g_d\|_{s,[1,Y_d]}.
$$

**Two balanced sets of prime divisors.** Put $\rho=\min(\delta,\omega)/5$ and use the prime intervals

$$
 Q_-=(X^{1/5-2\rho},X^{1/5-\rho}],\qquad
 Q_+=(X^{1/5+\rho},X^{1/5+2\rho}].
$$

Write $Q_*=Q_-\cup Q_+\subseteq Q$. Set $\alpha_p=1$ on $P_-$ and a constant negative value on $P_+$ such that $\sum_{p\in P}\alpha_p/(p-1)=0$. Define $\beta_q$ in the same way on $Q_*,Q_-,Q_+$. By the prime number theorem both sets of weights have modulus at most $2$ eventually. Put

$$
 A_1(n)=\sum_{p\in P,\ p\mid n}\alpha_p,\quad
 A_2(n)=\sum_{q\in Q_*,\ q\mid n}\beta_q,\quad W(n)=A_1(n)A_2(n).
$$

Let $W_+(n)$ be the same product with every weight replaced by $1$. For $n\le X$ each count is at most five, so $|W|\le100$ and $W_+\le25$.

<!-- break -->

## 4. Uniformity on a divisor slice

We give the analytic input in detail. For $d\le D$ put $Y=Y_d$ and

$$
 R_d(t)=W(dt)-W(d),\qquad 1\le t\le Y .
$$

Call a divisor regular here if its logarithmic exponent is outside both closed intervals of radius $\omega$ around $3/5$ and $4/5$. For each fixed $j\ge2$ and $B'>0$ we claim, uniformly over regular divisors,

$$
 \|R_d\|_{j,[1,Y]}\ll_{j,B',\omega,\delta} L^{-B'}. \tag{7}
$$

In particular this holds for **all** $d\le U^2$, including those for which $W(d)\ne0$.

Delete the primes dividing $d$ in $A_i(t)$ and denote the result by $A_i^{(d)}(t)$. The exact expansion is

$$
 R_d=A_1(d)A_2^{(d)}+A_2(d)A_1^{(d)}+A_1^{(d)}A_2^{(d)} .
$$

For $d<X^{3/5-\omega}$ the largest product modulus is at most $1.6 X^{2/5+2\rho}$. For $X^{3/5+\omega}<d<X^{4/5-\omega}$ the product term vanishes on $[1,Y]$, since the smallest product is $>0.7X^{2/5-2\rho}$. Only single primes of size at most $2X^{1/5+2\rho}$ remain. Above $X^{4/5+\omega}$ all terms vanish. Thus in either nonzero range, $Y\gg X^{1/5}$ and

$$
 R_d(t)=\sum_{m\mid t}a_m',\quad |a_m'|\ll1,\quad
 m\le Y X^{-\omega/3},\quad P^-(m)\ge X^{0.19}
 \quad(a_m'\ne0).
$$

Here $P^-(m)$ denotes the smallest prime factor. The reciprocal sum $\sum_m a_m'/m$ is $O(X^{-0.18})$. Indeed replacing $1/(p-1)$ by $1/p$ and deleting the bounded number of primes dividing $d$ each cost $O(X^{-0.18})$, and the product sum factors. On every progression $J\subseteq[1,Y]$ of step at most $X^{0.1}$, counting multiples gives

$$
 \left|\sum_{t\in J}R_d(t)\right|
 \ll Y(X^{-0.18}+X^{-\omega/3}). \tag{8}
$$

**Justification that (8) suffices here.** We use the quantitative inverse theorem of Leng, Sah and Sawhney [1, Thm. 1.2] and the Type I estimate of Teräväinen [2, Prop. 4.3]. We spell out the descent since arbitrary progression cancellation alone would not imply (7).

If (7) fails at level $L^{-B'}$, normalize $R_d$ by a fixed constant to be 1-bounded. The interval normalization in [1] and (2) differ by constants depending on $j$, by counting cubes. The inverse theorem yields a polynomial nilsequence of degree at most $j-1$, dimension $(\log L)^{O(1)}$, with correlation $\ge Y/T$ in absolute sum, where $T=\exp((\log L)^{O(1)})$. Its complexity and Lipschitz norm are at most $T$. We allow the exponent in $T$ to increase a bounded number of times, always keeping $T=X^{o(1)}$. The nilsequence can be taken 1-bounded by rescaling.

<!-- break -->

## 5. Descent and reflection against the prime weight

Split $[1,Y]$ into intervals $(x,2x]$ with $x$ successively halved from $Y/2$, discarding a tail of length $O(Y/T^2)$ after enlarging $T$ if needed. On one interval of length $x\ge Y/T$ the absolute correlation is at least $x/T$, with the enlarged convention for $T$. Integer endpoint rounding has negligible cost.

Suppose we have such a correlation on a progression inside this interval, initially the entire interval. Apply [2, Lem. 3.10] to the normalized $R_d$ times its progression indicator. At zero vertical frequency we have reduced the step already. Otherwise we have a nonzero vertical character with one-dimensional last central group. Complexity, Lipschitz norm, frequency and reciprocal relative correlation remain at most $T$ after enlargement. Apply [2, Prop. 4.3] to the original divisor sum, using its maximum over subprogressions. In the notation of [2, Def. 4.1] the factors are $a'$ and $1$, the coefficient square mean is bounded, and the second factor has bounded total variation with modulus one. Take the small parameter to be an inverse power of $T$, so the correlation meets the hypothesis of [2, Prop. 4.3] with base point and interval length both $x$.

The range alternative there would give $x\le T\,Y X^{-\omega/3}$ with enlarged $T$, impossible. The other alternative factors the polynomial sequence as $\epsilon g_*\gamma$ through a group of smaller step. The rational orbit has period $\le T$ and the smooth factor has increments bounded by $T/x$. Split the progression by the period and into intervals of length at most $x/(100T^4)$, using $O(T^5)$ pieces. Freeze the smooth factor on each piece. With bounds taken before this split, the total error is $\le x/(100T^2)$ for the normalized sum. On a piece retaining correlation, translate by the frozen factor and conjugate the subgroup by a bounded representative of the rational coset. The lower-step nilsequence has the same degree bound and no larger dimension. These metric and complexity bounds are exactly the lower-step construction in [2, proof of Prop. 7.1, (7.12)–(7.13)]. All losses have form $(T\log X)^{(2+\dim)^{O_j(1)}}$, allowed by our convention.

After at most $j-1$ steps, the absolute sum of $R_d$ on a progression is $\ge Y/T$. Its step is $O(T)$ by boundedness. This contradicts (8), proving (7).

**Reflection.** For any $g$ supported on $[1,2X]$ with $|g|\le1$, expansion of the integer cubes gives, with $r=2^s$,

$$
 \frac1X\sum_{N\in\mathbb Z}
 \|R_d(t)g(N-dt)\|_{s,[1,Y]}^r
 \ll_s \|R_d\|_{s+1,[1,Y]}^r. \tag{9}
$$

Indeed after replacing $N$ by $N+dt$ in the inner sum, the $g$-factor depends only on the increments $\mathbf h$ and is bounded by $2X$. Use Cauchy–Schwarz over $O_s(Y^s)$ increments. The sum of squares of $\sum_t\Delta_{\mathbf h}R_d(t)$ is exactly $Y^{s+2}\|R_d\|_{s+1,[1,Y]}^{2r}$, by adjoining one more increment. Here $\Delta$ denotes the conjugated product in (2). In more detail, writing $C(\mathbf h)=\sum_t\Delta_{\mathbf h}R_d(t)$, the bound for the left side of (9) is

$$
 \ll_s Y^{-s-1}\sum_{\mathbf h}|C(\mathbf h)|
 \ll_s Y^{-s-1+s/2}
 \left(Y^{s+2}\|R_d\|_{s+1,[1,Y]}^{2r}\right)^{1/2}.
$$

The powers of $Y$ cancel. The sum over all $N$ is legitimate since every norm power is nonnegative, only finitely many are nonzero and $R_d$ is independent of $N$. This last point is why the construction uses fixed bands in $X$ throughout the dyadic interval.

<!-- break -->

## 6. Evaluation of the surviving term

Write $G_*(k)=\mathbf1_{1\le k<N/2}\mathbf1_{N-k\ \mathrm{prime}}\log(N-k)$ on its indicated range, zero elsewhere. This already enforces the unit condition, since $N-k>k$. Apply (9) to $\mathbf1_{\mathbb P}(p)\log p\,\psi(p)$ on $[1,2X]$, divided by $O(ML)$. The moving cutoff $dt<N/2$ costs $O(L)$ in norm by the Fourier expansion of an interval and invariance under linear phases for $s\ge2$. Sum over the at most $M$ possible twists for each $d$. From (7), averaging and Markov's inequality, for any fixed $B'>0$ outside $O(XL^{-H})$ targets we have

$$
 \sum_{d\ \mathrm{regular},\ d\le D}Y_d\tau(d)^C
 \max_\psi\|R_d(t)G_*(dt)\psi(N-dt)\|_{s,[1,Y_d]}
 \le XL^{-B'}. \tag{10}
$$

Indeed $\sum_{d\le D}Y_d\tau(d)^C\le X(1+L)^{2^C}$ by $\tau(n)^C\le\tau_{2^C}(n)$, with $\tau_j$ the $j$-fold divisor function. The latter inequality follows prime by prime by encoding $C$ exponents between $0$ and $a$ by the counts of their $2^C$ possible threshold patterns at levels $1,\ldots,a$. For clarity, if the right side in (7) with $j=s+1$ is $O(L^{-B''})$, the average of the left side of (10) over the dyadic interval is

$$
 \ll_s X (1+L)^{2^C} M^2 L^2 L^{-B''},
$$

by taking the $r$-th root after averaging (9), then summing over twists and divisors. Choose $B''>B'+H+2^C+2C+4$ and take $B'=A+10$ below.

Use (6) in $\sum_k W(k)F(k)G_*(k)$. The prime-power term vanishes. On each slice replace $W(dt)$ by $W(d)$ using (10), the twist $1$ and the one-variable estimate following (6), at cost $O(XL^{2-B'})$. The single-divisor term disappears since $W(d)=0$ for $d\le U$. We obtain

$$
 \sum_k W(k)F(k)G_*(k)=
 \sum_{a,b\le U}\mu(a)\Lambda(b)W(ab)
 \sum_{ab\mid k}G_*(k)+o(X). \tag{11}
$$

If $W(ab)\ne0$ and $\Lambda(b)\ne0$, the two selected primes cannot both divide $a$ and must split between $a$ and $b$. Both are $\le U$, hence in $P_-,Q_-$. Their squares exceed $U$. Also $p>U/2$ for $p\in P_-$. The only possibilities contributing are

$$
 (a,b)=(p,q)\quad\text{or}\quad(qt,p),\qquad t\le U/q\ll X^{2\rho}.
$$

In both cases $W(ab)=1$. The modulus $pqt$ determines the selected $p,q$ uniquely since $t$ is smaller than all selected primes.

For use here and below, Bombieri–Vinogradov [3] gives, for every $R>0$,

$$
 \sum_{m\le X^{0.45}}\max_{(c,m)=1}\max_{y\le2X}
 \left|\sum_{\substack{p\le y\ \mathrm{prime}\\p\equiv c\bmod m}}\log p
 -\frac y{\varphi(m)}\right|\ll_R XL^{-R}. \tag{12}
$$

Removing proper powers costs $O(X^{0.95}L^2)$ in total. Thus each inner sum in (11) can be replaced by $\mathbf1_{(ab,N)=1}N/(2\varphi(ab))$ at total error $o(X)$, since the multiplicity is at most two and coefficients are $O(L)$. Nonunit classes give no primes of size $>N/2$.

<!-- break -->

## 7. Main term and the reverse orientation

From $(a,b)=(p,q)$ the contribution to (11) is

$$
 -\frac N2\!
 \sum_{\substack{p\in P_-\\p\nmid N}}\frac1{p-1}
 \sum_{\substack{q\in Q_-\\q\nmid N}}\frac{\log q}{q-1}
 =-\left(\frac52\log(8/7)\rho+o(1)\right)N . \tag{13}
$$

The prime number theorem and partial summation give the respective factors $(5\log(8/7)+o(1))/L$ and $(\rho+o(1))L$. Only boundedly many primes this large divide $N$.

For $(a,b)=(qt,p)$, the contribution divided by $-N/2$ is the product

$$
 \left(\sum_{\substack{p\in P_-\\p\nmid N}}\frac{\log p}{p-1}\right)
 \left(\sum_{\substack{q\in Q_-\\ q\nmid N}}\frac{1}{q-1}
 \sum_{\substack{t\le U/q\\(t,N)=1}}\frac{\mu(t)}{\varphi(t)}\right).
$$

The first factor is bounded. Here is an elementary way to make the second $o(1)$ uniformly in $N$. Define $b_N(t)=\mathbf1_{(t,N)=1}\mu(t)/\varphi(t)$. We have

$$
 b_N=(\mu(n)/n)*h_N,\qquad
 h_N(p^j)=
 \begin{cases}
 p^{-j},&p\mid N,\\
 -p^{-j}/(p-1),&p\nmid N
 \end{cases}
 \quad(j\ge1)
$$

with multiplicative $h_N$, as is checked on prime powers. Hence $\sum_n|h_N(n)|\ll\prod_{p\mid N}(1-1/p)^{-1}\ll\log L$. For the last inequality use Mertens' product estimate up to $L$ and bound the $O(L/\log L)$ larger factors individually. The identity $\sum_{d\le y}\mu(d)\lfloor y/d\rfloor=1$ gives $\sum_{d\le y}\mu(d)/d=O(1)$. Also

$$
 \sum_{d\le y}\frac{\mu(d)}d \log(y/d)=O(1)
$$

by replacing the logarithm by the harmonic sum through $y/d$ minus Euler's constant, at total error $O(1)$, and convolving. Thus the primitive $\int_1^y (\sum_{t\le u}b_N(t))\,du/u$ is $O(\log L)$ uniformly by convolution.

Interchange $q,t$ in the second factor. Partial summation with the prime number theorem (arbitrary log saving from (12) at modulus one, applied at the corresponding scale) replaces its $q$-sum by

$$
 \int_{X^{1/5-2\rho}}^{X^{1/5-\rho}}
 \left(\sum_{t\le U/u}b_N(t)\right)\frac{du}{u\log u}+o(1).
$$

Indeed $\sum_{t\le U}|b_N(t)|\ll L\log L$, and the replacement is uniform in the upper endpoint, including the removal of $q\mid N$ and replacement of $q-1$ by $q$. Substitute $y=U/u$ and integrate by parts. The remaining weight $1/\log(U/y)$ has supremum and total variation $O(1/L)$. The integral is $O((\log L)/L)$. This proves that (13) is the entire main term of (11).

<!-- break -->

## 8. Exact labels and exact moments

Fix arbitrary allowed $E,\mathcal D$ after $N$ is known. Add to $E$ every label divisible by any $d\in\mathcal D\setminus\mathcal D_0$ with $d\ge X^{2/5-3\rho}$, calling the enlarged set $E'$. Then

$$
 |E'|\le XL^{-K}+X^{1-\delta+3\rho}\le 2XL^{-K}.
$$

For each tested $d$ either the final function is zero on its whole slice, or $d$ is regular with $W(d)=0$. Indeed a smaller additional index cannot contain a selected pair. For free indices use the definition of $\mathcal D_0$. We may therefore start from (10) on every slice that remains.

**Solving the moment equations.** Work on the reflected primes $r'=N-k$ in each cell $I_j$ of (1) separately. Use the characters of primitive conductor $\le M$, one for each primitive character, including the trivial one. Evaluate them on $r'$ and multiply each by an orthonormal basis of polynomials up to degree $C$ in $\log r'$ for the probability measure proportional to $du/\log u$ on $I_j$. Denote these products by $\Phi_i$. They span the required moment functions there, since primes in the cells exceed $M$, and indicators of reduced residue classes expand in characters. Induced characters have the same values as their primitive versions here.

There are $O_C(M^2)$ products, uniformly $O_C(1)$ in modulus. Indeed the affine rescaling of the log interval to $[0,1]$ gives a density bounded above and below by absolute constants, so fixed-degree polynomial norm equivalence also gives bounded variation for the polynomial parts. The characters are orthonormal on the unit group modulo $\operatorname{lcm}(1,\dots,M)$ by uniqueness of the primitive conductor. Pairwise integrations require moduli at most $M^2$.

First omit no labels. With sums over primes in one cell, (12) yields for each fixed $R$,

$$
\begin{aligned}
 \sum_{r'} W_+(N-r')\overline{\Phi_i(r')}\Phi_l(r')
 &=\lambda_j\mathbf1_{i=l}+O_R(XL^{-R}),\\
 \sum_{r'} W(N-r')\overline{\Phi_i(r')}&=O_R(XL^{-R}),\\
 \lambda_j&=
 \int_{I_j}\frac{du}{\log u}
 \sum_{\substack{p\in P\\p\nmid N}}\frac1{p-1}
 \sum_{\substack{q\in Q_*\\q\nmid N}}\frac1{q-1}
 \asymp_\rho \frac{X}{ML^2}.
\end{aligned} \tag{14}
$$

To verify (14), expand the pair sums, use the residue $r'\equiv N\bmod pq$ and sum over units modulo the least common multiple $l'$ of the two character conductors. The moduli $pql'\le X^{0.45}$ are distinct for fixed $l'$ and the factors $pq,l'$ are coprime. Partial summation and the $O(M^2)$ residue cost are absorbed by (12). In detail, for a fixed pair coprime to $N$ and a product of characters $\chi$ modulo $l'$, the main term against a polynomial part $P_0$ is

$$
 \frac{1}{(p-1)(q-1)}
 \left(\frac{1}{\varphi(l')}\sum_{a\bmod l'}^{*}\chi(a)\right)
 \int_{I_j}P_0(u)\frac{du}{\log u}.
$$

The star restricts the sum to units. If $p$ or $q$ divides $N$ the progression contains no such prime. In the signed sum the balanced reciprocal sums vanish up to these negligible omitted primes. The same calculation on $(N/2,N]$ without characters, with the whole $Q$ replacing $Q_*$, proves $|\mathcal S_N|\ll X/L^2$ by counting with multiplicity.

<!-- break -->

## 9. Stability of the correction and tensor powers

Remove the labels in $E'$ in (14). Each entry changes by $O_C(XL^{-K})$. For definiteness take

$$
 K=\left\lceil 2^{s+3}\left(A+10C+2^{2C+2}+20\right)\right\rceil .
$$

With $R>K$ the Gram matrix has smallest eigenvalue at least $\lambda_j/2$, since the dimension times the entry error is $o(\lambda_j)$. Solve the Gram system with the second line of (14), after deletion, as right side. The resulting combination $P_j$ of the $\Phi_i$ satisfies

$$
 \|P_j\|_\infty\ll M^2 XL^{-K}/\lambda_j\ll L^{3C+2-K}.
$$

This uses the Euclidean norm of the evaluation vector and of the right side, each costing one square root of the dimension. Take the real part if necessary, since the required tests are real. On the remaining labels with $r'=N-k$ prime in $I_j$ set

$$
 v_1(k)=\frac{W(k)-W_+(k)\operatorname{Re}P_j(r')}{256}
$$

and put $v_1=0$ elsewhere. It has the asserted support and $|v_1|\le1$. The equations give exact zero moments for every cell, residue, and log power of (1).

**Cost in (3).** The correction term costs $\ll XL^{3C+2-K}ML(1+L)^{2^C}$ by its supremum bound. For the deletion term put $e_d=\#\{t\le Y_d:dt\in E'\}$. Counting cubes by their initial vertex gives a norm bound $O_s(ML)(e_d/Y_d)^{1/r}$, where $r=2^s$. Hölder gives the total bound

$$
 \ll_s ML \left(X(1+L)^{2^C}\right)^{1-1/r}
 \left(\sum_{k\in E'}\tau(k)^{C+1}\right)^{1/r}.
$$

By Cauchy–Schwarz the last sum inside parentheses is at most $|E'|^{1/2}(X(1+L)^{2^{2C+2}})^{1/2}$. With this $K$ both costs are $o(XL^{-A})$. Along with (10) this proves (3) at one copy. Neither arbitrary choice after $N$ nor deletion requires a union bound.

**Cost in the pairing.** By (6), $|F(k)G(k)|\ll L^2\tau(k)^2$. The correction contributes $o(X)$ using the divisor moments above. Deletion costs $\ll L^2 |E'|^{1/2} (X(1+L)^{16})^{1/2}=o(X)$. Thus (11)–(13) give

$$
 \mathcal L_1(v_1)=-\left(\frac{5\log(8/7)}{512}\rho+o(1)\right)N .
$$

For either sign of $v_1^{\otimes h}$, moments factor, frozen entries cost at most one and the box norms factor exactly. The same is true of the maxima over independent lists and the divisor sums. The two tested values are $(T^\times)^h\pm\kappa\mathcal L_1(v_1)^h$. The larger absolute value is at least $\kappa|\mathcal L_1(v_1)|^h$, proving (4), for instance with $c_{\delta,\omega}=5\rho\log(8/7)/1024$. $\square$

<!-- break -->

## 10. Verdict and remaining obligations

**Corollary for comparisons.** Fix any $\kappa>0$ in the stated range. A certificate required to dominate all tested values consistent with its information on the all-ones input must return at least $c_{\delta,\omega}\kappa N$, even after optimizing over $h$. This applies to arbitrary deterministic choices after inspecting the fixed array. For adaptive exact readings, follow the path on which every answer is one and collect its labels into $E$. The witness agrees on every such reading, including every word containing a read label. For a point query at a whole word, put just its first coordinate in $E$. Thus the budget also allows $\lfloor XL^{-K}\rfloor$ adaptive word queries regardless of $h$. A conditional argument with auxiliary premises true for the target and shared across the admitted multipliers encounters the same lower bound. These are direct consequences of (4).

**Corollary for the full cutoff.** When all indices through $U^2$ are included, the supremum in (4) lies between $|T^\times(N)|$ and $|T^\times(N)|+O_s(NL^{2-A})$ by $v=0$, (5) and the triangle inequality. This is uniform in $h$. Thus on the almost-all set of §4.6 this supremum is $o(N)$, while the restricted comparison above still fails on the intersection of the two good sets. The upper bound for variation alone says nothing small about the central value.

### (V) Verdict within the lower-bound interface

| Route | Verdict | Consequence of the theorem |
|:--|:--|:--|
| Construction | **Refuted** | The first corollary gives a linear lower bound on arbitrarily large even targets. |
| Conditional reduction | **Refuted** | Any eventually valid N1–N5 premises shared by all admissible multipliers leave the lower bound in force. |
| No-go | **Delivered** | Equation (4) holds for every allowed choice of indices, readings and copy number. Equation (5) identifies the limiting power exponent. |

### (P) What remains open

- The uniform estimate for the original $T^\times(N)$, including the exceptional targets of §4.6, and hence the estimate for $T(N)$ via §1.
- An unrestricted bridge or a conditional reduction meeting N1–N5. A proof can exploit the specific all-ones multiplier or information that distinguishes it from the two witnesses.
- A no-go covering the unrestricted inputs of §6.2. The results here do not restrict the use of arithmetic data outside the comparison requirement. Even within the tested interface, the optimal logarithmic cost at exponent $2/5$ is undetermined.

### Analytic references

[1] J. Leng, A. Sah and M. Sawhney, [Quasipolynomial bounds on the inverse theorem for the Gowers $U^{s+1}[N]$-norm](https://arxiv.org/abs/2402.17994), Theorem 1.2.

[2] J. Teräväinen, [Quantitative Gowers uniformity of the primes in intervals of length $X^{5/8+\varepsilon}$](https://arxiv.org/abs/2610.03707v2), version 2, Lemma 3.10, Definition 4.1, Proposition 4.3 and the end of the proof of Proposition 7.1. Only the general nilsequence and Type I tools are used.

[3] A. Strömbergsson, [Analytic Number Theory — Lecture Notes Based on Davenport's Book](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf), Theorem 21.1 and Remark 21.1. The use of Bombieri–Vinogradov makes the threshold ineffective.

This is a paper proof. It uses no numerical evidence, machine-checked local inputs or change of price.
