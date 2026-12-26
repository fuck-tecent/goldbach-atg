# Item 169 | A no-go theorem for the magnitude bridge

The surviving norm in S1 is too large on a positive proportion of even targets in every sufficiently large dyadic interval. The obstruction persists when signed terms can cancel locally or within a fixed small-prime part, even on arbitrarily high tensor powers. The signed Type-II estimate itself remains open here.

### The normalized diagonal

Use natural logarithms. For even $N$ write $\ell=\log N$, $U=\lfloor N^{1/5}\rfloor$ and $\Omega=\{1\le k<N/2:(k,N)=1\}$. With $\mu$ and $\Lambda$ the Möbius and von Mangoldt functions, put

$$
a_m=\sum_{\substack{d\mid m\\d>U}}\mu(d),\qquad
F(k)=\sum_{\substack{mn=k\\m,n>U}}a_m\Lambda(n),\qquad
G(k)=\Lambda(N-k).
$$

Let $B=\operatorname{supp}G$, $F_B=\mathbf1_B F$ and $x_k=F(k)G(k)$. The diagonal at $e_B$ in §3.2 of the problem has entries $\varphi(N)x_k$ and sum $\varphi(N)T^\times(N)$. We work in units of $T^\times$, dividing out precisely this known factor.

### Which signed sums may be taken first?

Write $s_N(k)=\prod_{p\le U}p^{v_p(k)}$ for the part of $k$ supported on primes at most $U$. Call two indices **compatible** if
$$
|k-j|\le 10^{-12}\ell\qquad\text{or}\qquad s_N(k)=s_N(j).
$$
For $h\ge1$, write $x(z)=\prod_{i=1}^h x_{z_i}$ on $B^h$. Two words are compatible if a permutation pairs their coordinates compatibly. Split the words among finitely many blocks using weights $w_c(z)\ge0$ with $\sum_c w_c(z)=1$. Require compatibility whenever $w_c(z)w_c(z')>0$ and $x(z)x(z')<0$. There is no restriction on pairs of the same sign. Allow the weights to depend on all the arithmetic data. The triangle inequality gives
$$
|T^\times(N)|\le D_h(w):=
\left(\sum_c\left|\sum_{z\in B^h}w_c(z)x(z)\right|\right)^{1/h}.
$$

### (T) No-go for surviving norms and compatible blocks

For every real $X$ with $L=\log X\ge10^{40}$, at least $10^{-20}X$ even integers $X<N\le2X$ satisfy both inequalities
$$
\boxed{\quad
\|F_B\|_2\|G\|_2\ge 10^{-7}N\ell^{3/5},
\qquad
D_h(w)\ge 10^{-12}N\ell^{1/5}
\quad}
$$
simultaneously for every $h\ge1$ and every admissible splitting. Thus no upper bound obtained by majorizing either quantity, even after optimizing the blocks and the copy number, can be uniformly $o(N)$.

## 1. Why isolated terms suffice

The proof finds large negative terms isolated among the indices of $B$. Every other term with the same small-prime part is nonpositive. For the targets counted in (T), we will construct $W_N\subseteq B$ with
$$
|W_N|\ge10^{-11}N\ell^{-9/5}.
\tag{1}
$$
Each $k\in W_N$ has $k=mq$, where $q>U$ and $r=N-k$ are primes, $s_N(k)=m$ is squarefree, $m>U$, and $a_m=-1$. Also
$$
\log q,\ \log r\ge \ell/2,\qquad
B\cap[k-10^{-12}\ell,k+10^{-12}\ell]=\{k\}.
\tag{2}
$$

### The sign survives changes of the large prime factors

For any $j\in B$ with $s_N(j)=m$, every $n>U$ dividing $j$ with $\Lambda(n)\ne0$ is a power of a prime greater than $U$. Indeed, the small-prime part is squarefree. Thus $j/n$ is a multiple of $m>U$, and its divisors up to $U$ are exactly those of $m$ up to $U$. The sum of $\mu$ over all divisors of any integer greater than one vanishes, so
$$
a_{j/n}=-\sum_{\substack{d\mid m\\d\le U}}\mu(d)=a_m=-1.
$$
Consequently $x_j\le0$, and for $k=mq$ the only contributing $n$ is $q$, giving $x_k=-(\log q)(\log r)$. By (2), every compatible index in $B$ has nonpositive sign.

### Arbitrary copy numbers

Put $A_N=\sum_{k\in W_N}|x_k|$. It follows from (1) and (2) that $A_N\ge10^{-12}N\ell^{1/5}$. Every word in $W_N^h$ has sign $(-1)^h$, as does every compatible word with nonzero product. Any block receiving part of a witness word therefore has no term of the opposite sign. Summing its absolute contribution over all such blocks gives
$$
D_h(w)^h\ge \sum_{z\in W_N^h}|x(z)|=A_N^h.
$$
This argument works even for overlapping blocks. For the original sector entries the same calculation gives a factor $\varphi(N)^h$ before taking the root.

### The norm bound

In the same way, $\|F_B\|_2^2\ge |W_N|\ell^2/4\ge10^{-12}N\ell^{1/5}$. The prime count proved next supplies at least $N/(20\ell)$ primes in $(N/2,N)$, each coprime to $N$ and contributing at least $\ell^2/4$ to $\|G\|_2^2$. Thus $\|G\|_2^2\ge N\ell/100$. Multiplication proves the first inequality of (T) once (1) and (2) are established.

## 2. Primes and a family of squarefree products

### Two elementary prime estimates

Write $\psi(t)=\sum_{n\le t}\Lambda(n)$, $\theta(t)=\sum_{p\le t}\log p$, and $A(y)=\sum_{\log p\le y}(\log p)/p$. Here and below $p$ denotes a prime. We use
$$
|A(y)-y|\le10\quad(y\ge1),\qquad
\#\{p:t<p\le2t\}\ge\frac{t}{10\log t}\quad(t\ge e^{100}).
\tag{3}
$$
Indeed, $\psi(2a)-\psi(a)\le\log\binom{2a}{a}\le 2a\log 2$ for integers $a\ge1$, by counting prime powers. Starting at integer $n\ge2$ and iterating with $a=\lceil n/2\rceil$ gives $\psi(n)\le 2(\log 2)(n+\lceil\log_2 n\rceil)\le4n$. Comparing $\log(n!)=\sum_{d\le n}\Lambda(d)\lfloor n/d\rfloor$ with $n\log n-n$ and $n\log n$ gives
$$
\log n-1\le\sum_{d\le n}\frac{\Lambda(d)}d\le\log n+4.
$$
The higher powers contribute at most $\sum_{j\ge2}(\log j)/(j(j-1))\le 2\sum_{j\ge2}j^{-3/2}\le4$. Take $n=\lfloor e^y\rfloor$ to obtain the first assertion.

For the second, take $n=\lfloor t\rfloor$. Each prime power contributes at most one copy of $\log p$ to $\log\binom{2n}{n}$, and powers in $(2n/3,n]$ contribute zero. The largest binomial coefficient in row $2n$ is at least $4^n/(2n+1)$. Hence
$$
\theta(2n)-\theta(n)\ge
2n\log 2-\log(2n+1)-\psi(2n/3)-\sqrt{2n}\log(2n).
$$
The last term bounds all higher powers by summing at most $\log(2n)$ per base. For $n\ge e^{99}$ the iterated bound gives $\psi(2n/3)\le n$ and the two other losses total at most $n/100$. The result exceeds $n/3$, which yields (3) upon dividing by $\log(2n)$.

### Growing the products

Fix $X,L$ as in (T). Start a separate tree at each prime $p_1$ satisfying $10^4<\log p_1\le2\cdot10^4$. At a node $d=p_1\cdots p_j$ write $u=\log d$. Stop at $u\ge L/1280$. Otherwise append every prime $p$ with
$$
u<\log p\le63u.
$$
Logarithms of the products more than double at each step, so all trees are finite. Each node has a unique history since primes increase strictly. Every leaf satisfies
$$
L/1280\le\log d\le L/20,\qquad j\ge2.
$$
The strict lower bound on each new prime will separate pairs of divisors. We first count leaves with a weight reflecting the number of those pairs.

## 3. A lower bound for the weight of the leaves

Put $\beta=6/5$. Give each node $d$ with $j$ primes the weight
$$
V(d)=\frac{2^j}{d(\log d)^\beta}.
$$
We show that the children of each node below the stopping threshold have total weight at least the weight of their parent. In particular there is always a child until the threshold is reached. For $u=\log d$, their weight divided by $V(d)$ is
$$
\sum_{u<\log p\le63u}\frac{2}{p}
\left(\frac{u}{u+\log p}\right)^\beta
=\int_{(u,63u]}f(y)\,dA(y),\qquad
f(y)=\frac{2}{y}\left(\frac{u}{u+y}\right)^\beta.
$$
Since $f$ decreases, partial summation and (3) bound the error in replacing $dA(y)$ by $dy$ by $20 f(u)\le40/u\le1/250$. Substitution of $t=u/(u+y)$ gives
$$
\int_u^{63u}f(y)\,dy
=2\int_{1/64}^{1/2}\frac{t^{\beta-1}}{1-t}\,dt
\ge 2\sum_{i=0}^{4}\frac{2^{-\beta-i}-64^{-\beta-i}}{\beta+i}.
$$
This is greater than $101/100$. Indeed, $2^{-6/5}>87/200$ and $64^{-6/5}<1/128$ by fifth powers. With these lower and upper substitutions the sum equals
$$
2\sum_{i=0}^4
\frac{(87/200)2^{-i}-(1/128)64^{-i}}{6/5+i}
=\frac{10897690425339}{10748155658240}>\frac{101}{100}.
$$
This proves the desired comparison with room for the error.

### From nodes to leaves

By (3), the sum of $2/p_1$ over the starting primes is at least $2(10^4-20)/(2\cdot10^4)>1/2$. Replacing all internal nodes successively by their children gives
$$
\sum_{\text{leaves }d}\frac{2^j}{d}
\ge (L/1280)^\beta\sum_{\text{leaves }d}V(d)
\ge\frac12\left(\frac{L}{1280\cdot 20000}\right)^\beta
\ge10^{-10}L^{6/5}.
\tag{4}
$$
The last inequality follows, for instance, from $1280\cdot20000<10^8$ and $10^{3/5}<5$.

### Why the exponent matters

For each leaf, the divisors will be grouped into $2^{j-1}$ pairs. Half the pairs give the desired sign. For each such pair we can add a prime from an interval of reciprocal prime mass at least $4\cdot10^4/L$. Thus the power $6/5$ in (4) leaves a gain of $L^{1/5}$ after imposing the Möbius cutoff.

## 4. Forcing the sign throughout the interval

### Positioning the cutoff between two divisors

For a leaf $d=p_1\cdots p_j$ put $y_1=\log p_1$. List the pairs
$$
(e,p_1 e),\qquad e\mid d/p_1,
$$
in increasing order of $e$. Each pair is consecutive in the full ordered list of divisors of $d$. In fact, if $e'>e$ and $p_i$ is the largest prime where their factorizations differ, then $i\ge2$ and
$$
\log(e'/e)\ge\log p_i-\sum_{2\le b<i}\log p_b>y_1.
$$
Exactly $2^{j-2}$ choices have $\mu(e)=-1$, by toggling $p_2$. For each of them take every prime $t$ satisfying
$$
L/5-\log e-y_1+1<\log t\le L/5-\log e-1.
\tag{5}
$$
These intervals are disjoint for fixed $d$. Their lengths are $y_1-2$. The upper endpoints are at most $L/5$, and the lower endpoints exceed $3L/20$ since $p_1e\le d$. Each has $\sum_t1/t\ge5(y_1-2-20)/L\ge 4\cdot10^4/L$ by (3).

Put $m=dt$. For every $X<N\le2X$ we have $et\le N^{1/5}<p_1et$, so $e\le U/t<p_1e$ by integrality of the products. Also $d<t\le U<m\le X^{1/4}$ and $d\le U$. The divisors of $m$ up to $U$ consist of all divisors of $d$ and the products $tf$ with $f\mid d$, $f\le U/t$. Therefore
$$
a_m=-\sum_{\substack{b\mid m\\b\le U}}\mu(b)
=\sum_{\substack{f\mid d\\f\le U/t}}\mu(f)=\mu(e)=-1.
$$
Here each earlier pair sums to zero, and only the first member of the chosen pair is present.

### A pool of distinct products

Let $\mathcal M$ be the set of these $m$. The largest prime factor recovers $t$. Then $d$ and (5) recover $e$. Thus (4) gives
$$
\sum_{m\in\mathcal M}\frac1m\ge\frac{10^4}{L}
\sum_{\text{leaves }d}\frac{2^j}{d}\ge10^{-6}L^{1/5}.
$$
Let $Q_m$ be the primes in $(X/(4m),X/(2m)]$, and let $\mathcal K=\{mq:m\in\mathcal M,\ q\in Q_m\}$. The largest prime $q>X^{3/4}/4$ recovers the representation uniquely. By (3),
$$
|Q_m|\ge\frac{X}{40mL},\qquad K:=|\mathcal K|\ge10^{-8}XL^{-4/5}.
\tag{6}
$$
All $k\in\mathcal K$ are odd, lie in $(X/4,X/2]$, and have the required small-prime part. We now count the targets for which they survive on $B$ in isolation.

## 5. Two elementary sieve bounds

Set $Z=X^{1/100}$, $Y=X^{1/1000}$, and $J(b)=b/\varphi(b)$ for positive integers $b$. We need the following two bounds.

* For nonzero integer $v$, the number of $r$ in an interval of length at most $2X$ with $r,r+v$ both primes greater than $Z$ is at most
  $10^7 XJ(|v|)/L^2$.
* For $m\in\mathcal M$, $b\le X^{1/10}$ and a reduced residue class modulo $b$, the number of $q\in Q_m$ in that class is at most $10^4 X/(m\varphi(b)L)$.

### A short proof of the upper sieve

Sieve an interval of length $T$, forbidding $\nu_p$ classes for selected primes $p\le Z$, where $1\le\nu_p\le2$ and $\nu_p<p$. On squarefree products of these primes put $g(p)=\nu_p/p$, $f(p)=g(p)/(1-g(p))$, extending both multiplicatively. Write $\mathcal D$ for such products up to $Z$, including $1$, and $H=\sum_{d\in\mathcal D} f(d)$.

For weights $\lambda_1=1$ and $\lambda_d$ on $\mathcal D$, sum the square of $\sum_d\lambda_d\mathbf1_d(n)$, where $\mathbf1_d$ requires a forbidden class at every prime dividing $d$. This majorizes the surviving count. By the Chinese remainder theorem the main term is $T$ times
$$
\sum_{d,e}\lambda_d\lambda_e g([d,e])
=\sum_{l\in\mathcal D}\frac{1}{f(l)}
\left(\sum_{\substack{d\in\mathcal D\\l\mid d}}\lambda_d g(d)\right)^2,
$$
since $\sum_{l\mid(d,e)}1/f(l)=1/g((d,e))$. Set the inner sum to $\mu(l)f(l)/H$, making the quadratic form $1/H$. Inversion gives
$$
\lambda_d g(d)=\frac{\mu(d)f(d)}H
\sum_{\substack{a\le Z/d\\(a,d)=1\\a\in\mathcal D}} f(a).
$$
This gives $\lambda_1=1$ and $|\lambda_d|\le1$, because $f(d)/g(d)=\sum_{b\mid d}f(b)$ and the products $ab$ in that expansion are distinct members of $\mathcal D$. Each pair has at most $[d,e]\le Z^2$ residue classes with rounding error at most one each, so the surviving count is at most $T/H+Z^4$.

### Evaluating the two bounds

Among products of selected primes up to $Y$, with probability proportional to $f(d)$ and no cutoff on $d$, the mean of $\log d$ is $\sum_{p\le Y}g(p)\log p\le2(\log Y+10)<(\log Z)/2$ by (3), omitting unselected primes. Hence $H\ge\frac12\prod_{p\le Y}(1-g(p))^{-1}$ over selected primes. The full product of $(1-1/p)^{-1}$ up to $Y$ exceeds $\log Y$ by harmonic summation.

Odd $v$ is impossible for a pair. For even $v$ exclude $0,-v$ at each prime. If $p\nmid v$, use $1-2/p\le(1-1/p)^2$. At $p\mid v$ only one class is excluded. Together these give $H\ge(\log Y)^2/(2J(|v|))$. For a progression write $q=a+bn$, omit primes dividing $b$ and exclude one class at each other prime. Then $H\ge(\log Y)/(2J(b))$ and $T=X/(4mb)$. Substituting gives both bounds, since $Z^4=X^{1/25}$ and $mb\le X^{7/20}$.

## 6. Controlling differences between products

The pair bound costs $J(|k-k'|)$. We need its average over our particular products. A uniform worst-case bound would lose the positive proportion. We show that for each $k\in\mathcal K$,
$$
\sum_{\substack{k'\in\mathcal K\\k'\ne k}}J(|k-k'|)\le10^7 K.
\tag{7}
$$

### Large divisors in the expansion

Use the identity $J(v)=\sum_{a\mid v}\mu^2(a)/\varphi(a)$, which follows by multiplication over primes. For $1\le v\le X$ the part with $a>X^{1/10}$ is at most
$$
X^{-1/20}\prod_{p\mid v}\left(1+\frac{\sqrt p}{p-1}\right)
\le\exp\left(-L/20+4\sqrt{2L}\right)\le1.
$$
Indeed $v$ has at most $2L$ distinct prime factors and $\sqrt p/(p-1)\le 2/\sqrt p$. Summing over the first $\lfloor 2L\rfloor$ positive integers bounds the logarithm of the product.

### Small divisors and congruences

Fix $m\in\mathcal M$ and write $k'=mq'$. For squarefree $a\le X^{1/10}$ factor $a=gb$ with $g=(a,m)$. If $a\mid k-mq'$, then $g\mid k$ and
$$
q'\equiv(k/g)(m/g)^{-1}\pmod b.
$$
Here $(m/g,b)=1$, and a nonunit class gives no solutions as $q'>b$. Modulus one imposes no condition. Use the progression estimate of §5 and enlarge the nonnegative sums. The contribution of the small divisors over $q'\in Q_m$, $mq'\ne k$, is at most
$$
\frac{10^4 X}{mL}
\sum_{g\mid k}\frac{\mu^2(g)}{\varphi(g)}
\sum_{b\ge1}\frac{\mu^2(b)}{\varphi(b)^2}
\le\frac{10^4 X}{mL}\,J(k)e^2.
$$
Indeed $\sum_p(p-1)^{-2}\le2$. We also have $J(k)\le2$. The ordered prime factors of $k$ have logarithms greater than $10^4$ for the first and greater than $2^{i-2}10^4$ for the $i$-th, $i\ge2$. This follows from the growth rule, then $t>d$ and $q>dt$. Thus $\log J(k)\le\sum_{p\mid k}1/(p-1)\le 3/10^4$, using $p-1\ge\log p$.

By (6), the small divisors contribute at most $40\cdot10^4\cdot 2e^2 |Q_m|$, and the large divisors at most $|Q_m|$. Summing over $m$ proves (7).

For later use the same divisor expansion gives, for any $D\ge1$,
$$
\sum_{v\le D}J(v)\le D\prod_p\left(1+\frac1{p(p-1)}\right)\le eD<3D,
\tag{8}
$$
since $\sum_{n\ge2}1/(n(n-1))=1$.

## 7. Counting targets with isolated witnesses

### Keeping nearby prime powers away

Fix $k\in\mathcal K$. For each prime $3X/4<r\le3X/2$ put $N=k+r$. Then $N$ is even, $X<N\le2X$, $k<N/2$, and $(k,N)=(k,r)=1$ because $k<r$. Thus $k\in B$. Also $\log q,\log r\ge\ell/2$. By (3) there are at least $X/(20L)$ choices for $r$.

Set $D=\lfloor10^{-11}L\rfloor$, so $D\ge10^{-12}\ell$. Discard $r$ if $r+v$ is a prime power for any integer $0<|v|\le D$. All shifted numbers lie in $(Z,2X]$. For primes use the pair bound and (8). For higher powers there are at most $\sqrt{2X}\log(2X)/\log 2\le4\sqrt X L$ possibilities per shift. Altogether the number discarded is at most
$$
6\cdot10^7 D X/L^2+8D\sqrt X L\le X/(100L).
$$
At least $X/(40L)$ choices remain. For these $r$, any other $j\in B$ within distance $D$ of $k$ would make $N-j=r+(k-j)$ a forbidden prime power. This proves (2).

### A second moment in the target

For each even $X<N\le2X$, let $W_N$ be the $k$ retained at this $N$ and put $C_N=|W_N|$. The construction yields
$$
\sum_N C_N\ge \frac{XK}{40L}.
$$
For $k\ne k'$ contributing at the same $N$, both $r=N-k$ and $r+(k-k')=N-k'$ are primes greater than $Z$. Applying the pair bound and (7) to ordered pairs gives
$$
\sum_N C_N^2\le 2XK+
\frac{10^7X}{L^2}\sum_{k\in\mathcal K}\sum_{k'\ne k}J(|k-k'|)
\le\frac{10^{15}XK^2}{L^2}.
$$
In the last step (6) gives $K\ge L^2$. There are at most $X$ even targets. Those with $C_N<K/(100L)$ contribute at most $XK/(100L)$ to the first moment. The remaining targets contribute at least $XK/(100L)$, so Cauchy–Schwarz gives at least
$$
\frac{(XK/(100L))^2}{10^{15}XK^2/L^2}
=10^{-19}X
$$
such targets. For each, (6) gives $C_N\ge10^{-10}XL^{-9/5}\ge10^{-11}N\ell^{-9/5}$. This proves (1), with more targets than required. Section 1 now proves (T).

## 8. Consequences for the magnitude bridge

### Pressure and uniformity

The proof used only the original arithmetic data. To interpret it in the calculus, take the fixed trivial-valuation price supplied in §3.2 of the problem. The pressure identity there gives, on the targets of (T),
$$
e^{P_p(b)}\|F\|_2\|G\|_2
=\|F_B\|_2\|G\|_2\ge 10^{-7}N(\log N)^{3/5}.
$$
Thus S1 is false even with the exact contraction factor. The same obstruction applies to any estimate majorizing $\sum_{k\in B}|F(k)G(k)|$, by singleton blocks. These conclusions concern the normalized input itself. There is no rescaling or change of score. The only source total in §3.2 is $mn\,e_\Omega$, so the counting charge is zero at every blocking size. The threshold $L\ge10^{40}$ works for all the displayed comparisons.

### A necessary amount of cancellation

For an unrestricted one-copy splitting define $M_c=\sum_{k\in W_N}w_c(k)|x_k|$ and $P_c=\sum_{j:x_j>0}w_c(j)x_j$. By retaining the negative part of each block sum we get
$$
\sum_c\left|\sum_{k\in B}w_c(k)x_k\right|
\ge A_N-\sum_c\min(M_c,P_c).
$$
Every positive term paired with witness mass lies farther than $10^{-12}\log N$ from the witness and has a different small-prime part. Even a single global block giving an $o(N)$ bound must therefore offset at least $10^{-12}N(\log N)^{1/5}-o(N)$ of this negative mass on the exhibited targets. This is a necessary condition. For every target, including those with few witnesses, put $S_N=\sum_{j\in B\setminus W_N}x_j$ with $W_N$ from §7. The exact output needed is $S_N=A_N+o(N)$ uniformly in the dyadic interval. Taking this as a hypothesis would violate N2.

### (V) Route verdicts

| Route | Verdict | Consequence of (T) |
|---|---|---|
| Construction | Refuted in the stated class | S1 fails. Compatible signed blocks also fail, uniformly over copy numbers. A construction outside that class must account for the cancellation quantified above. |
| Conditional reduction | Reduced to a new arithmetic input | Find an $H$ meeting N1–N5 and derive the uniform balance $S_N=A_N+o(N)$ from it and §3.2 of the problem. Any $H$ forcing S1 or an admissible $D_h(w)=o(N)$ fails on the exhibited targets. |
| No-go | Delivered | (T) excludes the two stated majorants, including their optimization, on the original normalized arrays. |

### (P) What remains open

The unrestricted signed estimate $T^\times(N)=o(N)$, equivalently $T(N)=o(N)$ by §3.4 of the problem, remains unresolved here. A proof via S2 must control the balance across the separated terms for all sufficiently large even $N$. S3, other encodings and other uses of pressure remain open insofar as they escape these majorants. No sufficient hypothesis satisfying N1–N5 is asserted.
