# Common neighbours of three labels in $G_n$, and bicliques in Diophantine graphs

> This package omits the external script described here.

**Conventions.** $n$ is a nonzero integer. A *square* is the square of an
integer ($0$ included). $\sqrt{\ }$ is the nonnegative square root, $\log$ the
natural logarithm, and $p$ always denotes a prime in Section 5. All definitions
($G_n$, common neighbour, $D(V)$, Diophantine graph on $m$ vertices, $K_{s,t}$,
"contains", $\mathcal N_n(a,b,c)$, chromatic number) are those of `target.md`.
In particular, for positive integers $a<b<c$,
$$\mathcal N_n(a,b,c)=\{x\in\mathbb Z_{>0}: ax+n,\ bx+n,\ cx+n \text{ are squares}\}.$$

The only specialized result taken from the literature without proof is a
theorem of Bennett on simultaneous rational approximation (Theorem 3.1 below),
quoted with its exact hypotheses. The auxiliary lemmas (a determinant estimate,
a quadratic character sum, Gallagher's larger sieve, Chebyshev-type prime
bounds, Pell's equation) are proved here. Standard textbook facts are used
without proof, among them the mean value theorem and Rolle's theorem, the
Cauchy–Schwarz and Hölder inequalities, Legendre's formula for the exponent of
a prime in a factorial, and the basic properties of the quadratic character of
$\mathbb F_p$.

**Plan.**
Section 1: elementary facts on divided differences.
Section 2: a $3\times3$ determinant of square roots does not vanish and is
small; for integer data this forces fast growth of common neighbours (a *gap
principle*).
Section 3: Bennett's theorem gives growth in the opposite direction (at most
polynomial).
Section 4: Theorem 1. Section 5: Theorem 2. Section 6: Theorem 3.

---

## 1. Divided differences

Let $t_3<t_2<t_1$ be real numbers, $I=[t_3,t_1]$, and $f$ a real function that
is twice continuously differentiable on an open interval containing $I$. Put
$$f[t_1,t_2]=\frac{f(t_2)-f(t_1)}{t_2-t_1},\quad f[t_2,t_3]=\frac{f(t_3)-f(t_2)}{t_3-t_2},\quad f[t_1,t_2,t_3]=\frac{f[t_2,t_3]-f[t_1,t_2]}{t_3-t_1}.$$

**Lemma 1.1.** There are $\xi,\eta\in(t_3,t_1)$ with $f[t_1,t_2]=f'(\xi)$ and
$f[t_1,t_2,t_3]=\tfrac12 f''(\eta)$.

*Proof.* The first equality is the mean value theorem on $[t_2,t_1]$. For the
second, let $P(t)=f(t_1)+f[t_1,t_2](t-t_1)+f[t_1,t_2,t_3](t-t_1)(t-t_2)$.
Then $P(t_1)=f(t_1)$, $P(t_2)=f(t_1)+(f(t_2)-f(t_1))=f(t_2)$ and
$$P(t_3)=f(t_1)+f[t_1,t_2](t_3-t_1)+\big(f[t_2,t_3]-f[t_1,t_2]\big)(t_3-t_2)
=f(t_1)+f[t_1,t_2](t_2-t_1)+f[t_2,t_3](t_3-t_2)=f(t_3).$$
So $f-P$ vanishes at $t_3<t_2<t_1$; by Rolle's theorem $(f-P)'$ vanishes at a
point of $(t_3,t_2)$ and at a point of $(t_2,t_1)$, and again by Rolle's
theorem $(f-P)''$ vanishes at some $\eta\in(t_3,t_1)$. Since
$P''=2f[t_1,t_2,t_3]$, this is the claim. $\blacksquare$

---

## 2. The determinant and the gap principle

Let $0<a<b<c$ and $0<x<y<z$ be real numbers with $ax+n\ge 0$. Then
$ij+n\ge ax+n\ge0$ for $n<0$, and $ij+n>0$ for $n>0$, for all
$i\in\{a,b,c\}$, $j\in\{x,y,z\}$. Define
$$D=\det\begin{pmatrix}\sqrt{ax+n}&\sqrt{ay+n}&\sqrt{az+n}\\ \sqrt{bx+n}&\sqrt{by+n}&\sqrt{bz+n}\\ \sqrt{cx+n}&\sqrt{cy+n}&\sqrt{cz+n}\end{pmatrix},\qquad
\Lambda=\frac{cz}{a^3b\,x^3y},$$
and $t_1=1/x>t_2=1/y>t_3=1/z>0$, $I=[t_3,t_1]$.

**Lemma 2.1 (nonvanishing).** If $ax+n>0$ then $D\neq 0$.

*Proof.* For $i\in\{a,b,c\}$ and $t\in I$ we have $i+nt>0$: if $n>0$ this is
clear, and if $n<0$ then $i+nt\ge a+n t_1=(ax+n)/x>0$. Hence
$\varphi_i(t)=\sqrt{i+nt}$ is positive and smooth on a neighbourhood of $I$.
Since $\sqrt{ij+n}=\sqrt j\,\varphi_i(1/j)$, factoring $\sqrt j$ out of each
column gives $D=\sqrt{xyz}\,\det(\varphi_i(t_k))_{i\in\{a,b,c\},k\in\{1,2,3\}}$.

Suppose $D=0$. The rows of $(\varphi_i(t_k))$ are then linearly dependent: there
is $(\alpha,\beta,\gamma)\ne(0,0,0)$ with
$F=\alpha\varphi_a+\beta\varphi_b+\gamma\varphi_c$ vanishing at $t_1,t_2,t_3$.
Put $g_i=\varphi_i/\varphi_a$ ($i=b,c$) and $G=F/\varphi_a=\alpha+\beta g_b+\gamma g_c$.
$G$ vanishes at $t_3<t_2<t_1$, so by Rolle's theorem $G'(\tau_1)=G'(\tau_2)=0$
for some $\tau_1\in(t_3,t_2)$, $\tau_2\in(t_2,t_1)$. From
$g_i^2=1+\frac{i-a}{a+nt}$ we get $2g_ig_i'=-\frac{n(i-a)}{(a+nt)^2}$, i.e.
$$g_i'(t)=-\frac{n(i-a)}{2(i+nt)^{1/2}(a+nt)^{3/2}}\neq0\qquad(t\in I).$$
Hence $G'=g_c'\,(\beta\rho+\gamma)$ with
$$\rho(t)=\frac{g_b'(t)}{g_c'(t)}=\frac{b-a}{c-a}\Big(1+\frac{c-b}{b+nt}\Big)^{1/2}.$$
Since $c>b$, $n\ne0$ and $b+nt>0$ on $I$, $t\mapsto (c-b)/(b+nt)$ is strictly
monotone on $I$, so $\rho$ is injective there. From
$\beta\rho(\tau_1)+\gamma=0=\beta\rho(\tau_2)+\gamma$ we get
$\beta(\rho(\tau_1)-\rho(\tau_2))=0$, so $\beta=0$, then $\gamma=0$, then
$G\equiv\alpha$ and $\alpha=G(t_1)=0$: a contradiction. $\blacksquare$

**Lemma 2.2 (upper bound).**

* (a) If $n>0$, then $D^2<\frac9{64}\big(1+\frac n{ax}\big)n^6\Lambda$.
* (b) If $n<0$ and $ax>|n|$, then, with $\delta=|n|/(ax)<1$,
  $D^2<\frac9{64}(1-\delta)^{-4}n^6\Lambda$.

Consequently
$$ax\ge 2|n|\ \Longrightarrow\ D^2<\tfrac94\,n^6\Lambda,\tag{2.1}$$
$$n=1\ \text{and}\ ax\ge1\ \Longrightarrow\ D^2<\tfrac9{32}\Lambda .\tag{2.2}$$

*Proof.* Let $f_i(t)=(1+nt/i)^{1/2}$ for $i\in\{a,b,c\}$. For $0<t\le t_1$:
if $n>0$ then $1+nt/i>1$; if $n<0$ then $1+nt/i\ge1-|n|t_1/a=1-\delta>0$.
So each $f_i$ is positive and smooth on a neighbourhood of $I$.
Since $\sqrt{ij+n}=\sqrt{ij}\,f_i(1/j)$, factoring $\sqrt i$ from the rows and
$\sqrt j$ from the columns,
$$D=\sqrt{abc\,xyz}\;\det\big(f_i(t_k)\big).\tag{2.3}$$
Let $C_k$ be the column $(f_i(t_k))_i$ and $E_1,E_2,E_3$ the columns with
entries $f_i[t_1,t_2]$, $f_i[t_2,t_3]$, $f_i[t_1,t_2,t_3]$. Then
$C_2-C_1=(t_2-t_1)E_1$, $C_3-C_2=(t_3-t_2)E_2$ and $E_2-E_1=(t_3-t_1)E_3$, so by
column operations
$$\det(C_1,C_2,C_3)=\det(C_1,C_2-C_1,C_3-C_2)=(t_2-t_1)(t_3-t_2)\det(C_1,E_1,E_2)
=(t_2-t_1)(t_3-t_2)(t_3-t_1)\det(C_1,E_1,E_3).$$
Here
$$|(t_2-t_1)(t_3-t_2)(t_3-t_1)|=\Big(\frac1x-\frac1y\Big)\Big(\frac1y-\frac1z\Big)\Big(\frac1x-\frac1z\Big)<\frac1x\cdot\frac1y\cdot\frac1x=\frac1{x^2y}.\tag{2.4}$$
By Lemma 1.1, the row of $(C_1,E_1,E_3)$ belonging to $i$ is
$\big(f_i(t_1),\,f_i'(\xi_i),\,\tfrac12 f_i''(\eta_i)\big)$ with
$\xi_i,\eta_i\in(t_3,t_1)$, where
$$f_i'(t)=\frac n{2i}\Big(1+\frac{nt}i\Big)^{-1/2},\qquad \tfrac12 f_i''(t)=-\frac{n^2}{8i^2}\Big(1+\frac{nt}i\Big)^{-3/2}.$$
For $0<t\le t_1$ and $i\ge a$ we have $|nt/i|\le |n|/(ax)$, hence:

* if $n>0$, with $\mu^2=1+n/(ax)$: $0<f_i(t_1)\le\mu$, $|f_i'|\le \frac n{2i}$,
  $\frac12|f_i''|\le\frac{n^2}{8i^2}$;
* if $n<0$: $0<f_i(t_1)<1$, $|f_i'|\le\frac{|n|}{2i}(1-\delta)^{-1/2}$,
  $\frac12|f_i''|\le\frac{n^2}{8i^2}(1-\delta)^{-3/2}$.

Expanding $\det(C_1,E_1,E_3)$ gives six terms
$\pm f_i(t_1)f_j'(\xi_j)\tfrac12 f_k''(\eta_k)$, $(i,j,k)$ running over the
orderings of $(a,b,c)$, so $(j,k)$ runs over the six ordered pairs of distinct
elements of $\{a,b,c\}$. For such a pair $jk^2\ge a^2b$, with equality only for
$(j,k)=(b,a)$: if $k=a$ then $jk^2\ge ba^2$; if $k=b$ then $jk^2\ge ab^2>a^2b$;
if $k=c$ then $jk^2\ge ac^2>a^2b$. Hence $\sum_{(j,k)}1/(jk^2)<6/(a^2b)$ and
$$|\det(C_1,E_1,E_3)|\le\frac{|n|^3}{16}\,\kappa\sum_{(j,k)}\frac1{jk^2}<\frac{3|n|^3\kappa}{8a^2b},\qquad
\kappa=\begin{cases}\mu&(n>0),\\(1-\delta)^{-2}&(n<0).\end{cases}$$
Combining with (2.3), (2.4) and $\sqrt{abc\,xyz}/(x^2y\,a^2b)=\Lambda^{1/2}$:
$|D|<\tfrac38|n|^3\kappa\Lambda^{1/2}$. Squaring gives (a) and (b).

If $ax\ge2|n|$: for $n>0$, $\mu^2\le\tfrac32$ and (a) gives
$D^2<\frac{27}{128}n^6\Lambda<\frac94n^6\Lambda$; for $n<0$, $\delta\le\frac12$,
$(1-\delta)^{-4}\le16$ and (b) gives $D^2<\frac94n^6\Lambda$. This is (2.1).
If $n=1$ and $ax\ge1$, then $\mu^2=1+1/(ax)\le2$ and (a) gives $D^2<\frac9{32}\Lambda$. This is (2.2). $\blacksquare$

**Corollary 2.3 (gap principle).** Let $a<b<c$ be positive integers and
$x<y<z$ elements of $\mathcal N_n(a,b,c)$.

* (a) If $ax\ge 2|n|$, then $4a^3b\,x^3y<9n^6cz$, hence $z>\dfrac{8x^3y}{9n^6c}$.
  If moreover $x>\max\{c,(10|n|)^6\}$, then $z>xy$.
* (b) If $n=1$, then $32a^3b\,x^3y<9cz$, hence $z>\dfrac{64x^3y}{9c}$.
  If moreover $x>c$, then $z>7x^2y$.

*Proof.* All nine numbers $ij+n$ ($i\in\{a,b,c\}$, $j\in\{x,y,z\}$) are squares,
so $D$ is the determinant of a matrix of nonnegative integers and
$D\in\mathbb Z$. In (a), $ax+n\ge 2|n|+n\ge|n|>0$; in (b), $ax+1>0$. By Lemma
2.1, $D\ne0$, so $D^2\ge1$.

(a) By (2.1), $1<\frac94n^6\Lambda$, i.e. $4a^3bx^3y<9n^6cz$. As $a\ge1$,
$b\ge2$, $a^3b\ge2$ and $z>8x^3y/(9n^6c)$. If $x>\max\{c,(10|n|)^6\}$, then
$ax\ge x>10^6n^6\ge 2|n|$, and
$\frac{8x^3y}{9n^6c}=\frac{8x}{9n^6}\cdot\frac xc\cdot xy>xy$ because
$8x/(9n^6)>8\cdot10^6/9>1$ and $x/c>1$.

(b) Here $a,x\ge1$, so (2.2) applies: $1<\frac9{32}\Lambda$, i.e.
$32a^3bx^3y<9cz$, and $a^3b\ge2$ gives $z>64x^3y/(9c)$. If $x>c$ this exceeds
$\frac{64}9x^2y>7x^2y$. $\blacksquare$

**Example 2.4.** For $n=3$, rows $(a,b,c)=(1,6,286)$ and columns
$(x,y,z)=(1,13,253)$ all nine numbers $ij+3$ are squares and
$D=\det\begin{pmatrix}2&4&16\\3&9&39\\17&61&269\end{pmatrix}=-12$. Here
$ax=1<2|n|$, so only Lemma 2.2(a) applies:
$D^2=144<\frac9{64}\cdot 4\cdot 3^6\cdot\Lambda\approx 3.80\cdot10^5$
($\Lambda=286\cdot253/(6\cdot13)$).

---

## 3. Polynomial growth from Bennett's theorem

**Theorem 3.1 (Bennett, J. reine angew. Math. 498 (1998), Theorem 3.2).**
If $a_i,p_i,q$ and $N$ are integers for $0\le i\le2$, with $a_0<a_1<a_2$,
$a_j=0$ for some $0\le j\le 2$, $q$ nonzero and $N>M^9$, where
$M=\max_{0\le i\le2}|a_i|$, then
$$\max_{0\le i\le 2}\Big|\sqrt{1+\frac{a_i}N}-\frac{p_i}q\Big|>(130N\Upsilon)^{-1}q^{-\lambda},$$
where
$$\lambda=1+\frac{\log(33N\Upsilon)}{\log\Big(1.7N^2\prod_{0\le i<j\le2}(a_i-a_j)^{-2}\Big)},\qquad
\Upsilon=\begin{cases}\dfrac{(a_2-a_0)^2(a_2-a_1)^2}{2a_2-a_0-a_1}&\text{if }a_2-a_1\ge a_1-a_0,\\[2mm]
\dfrac{(a_2-a_0)^2(a_1-a_0)^2}{a_1+a_2-2a_0}&\text{if }a_2-a_1<a_1-a_0.\end{cases}$$

(The hypotheses are exactly those printed by Bennett: integrality, the
ordering, one of the $a_i$ equal to $0$, $q\neq0$ and $N>M^9$. Some later
quotations add $M\ge3$; in our application $M\ge4$, so either version
applies. The factor $q^{-\lambda}$ is printed so. For $q<0$ it is read as
$|q|^{-\lambda}$, because the exponent is real; replacing $p_i,q$ by
$-p_i,-q$ does not change the left side. The proof below uses the theorem
with $q\ge1$ only.)

**Proposition 3.2.** Let $a_1<a_2<a_3$ and $b_1<b_2$ be positive integers such
that $a_ib_j+n$ is a square for $i\in\{1,2,3\}$, $j\in\{1,2\}$. If $a_3\ge7$ and
$b_1>a_3^{17}|n|^{10}$, then $b_2<b_1^{120}$.

(This statement is Proposition 3.1 of K. M. Tsang and C. H. Yip, *Bipartite
Diophantine tuples and their applications*, arXiv:2512.03441; a complete proof
follows.)

*Proof.* Note $b_1>a_3^{17}|n|^{10}\ge7^{17}|n|$, so $b_1>|n|$ and
$a_ib_j\ge b_1>|n|$. Write $a_ib_1+n=r_i^2$, $a_ib_2+n=s_i^2$ with integers
$r_i,s_i>0$, and put $t=r_3$, $z=s_3$.

*Step 1 (approximations).* For $i=1,2$,
$$a_iz^2-a_3s_i^2=a_i(a_3b_2+n)-a_3(a_ib_2+n)=-n(a_3-a_i).\tag{3.1}$$
Let $\theta_i=\frac{r_i}{t}\sqrt{a_3/a_i}$. Then
$\theta_i^2=\frac{a_3(a_ib_1+n)}{a_i(a_3b_1+n)}=1+\frac{n(a_3-a_i)}{a_it^2}$.
With
$$N=a_1a_2t^2,\qquad c^{(1)}=n(a_3-a_1)a_2,\qquad c^{(2)}=n(a_3-a_2)a_1$$
this says $\theta_1=\sqrt{1+c^{(1)}/N}$, $\theta_2=\sqrt{1+c^{(2)}/N}$. Let
$q=a_1a_2tz$, $P_1=a_2a_3r_1s_1$, $P_2=a_1a_3r_2s_2$, so
$P_i/q=a_3r_is_i/(a_itz)$. Using (3.1),
$$\theta_i-\frac{P_i}q=\frac{r_i\sqrt{a_3}}{a_itz}\big(z\sqrt{a_i}-s_i\sqrt{a_3}\big)
=\frac{r_i\sqrt{a_3}}{a_itz}\cdot\frac{-n(a_3-a_i)}{z\sqrt{a_i}+s_i\sqrt{a_3}},$$
so $|\theta_i-P_i/q|=\theta_i\kappa_i\,|n|(a_3-a_i)/(a_iz^2)$ with
$\kappa_i=z\sqrt{a_i}/(z\sqrt{a_i}+s_i\sqrt{a_3})\in(0,1)$. If $n<0$ then
$\theta_i<1$. If $n>0$, (3.1) gives $s_i\sqrt{a_3}>z\sqrt{a_i}$, so
$\kappa_i<\frac12$, and $t^2>a_3b_1$, $b_1>n$ give
$\theta_i^2<1+\frac n{a_ib_1}<2$. In both cases $\theta_i\kappa_i<1$, so
$$\Big|\theta_i-\frac{P_i}q\Big|<\frac{a_3|n|}{a_1z^2}\qquad(i=1,2).\tag{3.2}$$

*Step 2 (hypotheses of Theorem 3.1).* Since
$(a_3-a_1)a_2-(a_3-a_2)a_1=a_3(a_2-a_1)>0$, the integers $0,c^{(2)},c^{(1)}$
are distinct, $c^{(1)},c^{(2)}$ have the sign of $n$, and
$|c^{(2)}|<|c^{(1)}|$. Let $a_0'<a_1'<a_2'$ be these three integers in
increasing order: $(0,c^{(2)},c^{(1)})$ if $n>0$ and $(c^{(1)},c^{(2)},0)$ if
$n<0$. One of them is $0$, and in both cases
$$M=\max|a_i'|=a_2'-a_0'=|n|(a_3-a_1)a_2\ \ (\ge 1\cdot2\cdot2=4),$$
the other two differences being $|n|(a_3-a_2)a_1$ and $|n|a_3(a_2-a_1)$. Hence
$$\Pi:=\prod_{0\le i<j\le 2}(a_i'-a_j')^2=n^6a_1^2a_2^2a_3^2(a_3-a_1)^2(a_3-a_2)^2(a_2-a_1)^2.\tag{3.3}$$
Take $p_i'=q$ for the index with $a_i'=0$, $p_i'=P_1$ where $a_i'=c^{(1)}$ and
$p_i'=P_2$ where $a_i'=c^{(2)}$; then the left side of Theorem 3.1 is
$\max(|\theta_1-P_1/q|,|\theta_2-P_2/q|)$. All of $a_i',p_i',q,N$ are integers
and $q\ge1$. Finally $N>M^9$: since $|n|<b_1\le\frac12a_3b_1$, we have
$t^2=a_3b_1+n>\frac12a_3b_1$, so with $a_1a_2\ge2$ and $M<|n|a_3^2$,
$$N=a_1a_2t^2>a_3b_1>a_3^{18}|n|^{10}\ge(a_3^2|n|)^9>M^9.$$

*Step 3 ($\Upsilon$ and $\lambda$).* Let $A=a_2'-a_1'$, $B=a_1'-a_0'$, positive
integers with $A+B=M$. If $A\ge B$ then $\Upsilon=M^2A^2/(2A+B)$; from
$2A+B\le3A$ we get $\Upsilon\ge M^2A/3\ge\frac{16}3$, and from
$2A^2<(A+B)(2A+B)$ we get $\Upsilon<\frac12M^3$. The case $A<B$ is the same
with $A,B$ exchanged. Thus
$$1<\Upsilon<\tfrac12M^3=\tfrac12|n|^3(a_3-a_1)^3a_2^3.\tag{3.4}$$
Put
$$X=\frac{1.7N^2}{\Pi}=\frac{1.7t^4}{n^6a_3^2(a_3-a_1)^2(a_3-a_2)^2(a_2-a_1)^2},\qquad
Y=\frac X{33N\Upsilon}=\frac{1.7t^2}{33\,n^6a_1a_2a_3^2(a_3-a_1)^2(a_3-a_2)^2(a_2-a_1)^2\,\Upsilon},$$
so $\lambda=1+\log(33N\Upsilon)/\log X$.

*Lower bound for $Y$.* By (3.4) the denominator of $Y$ is less than
$$\tfrac{33}2|n|^9\,\big[a_1(a_3-a_1)\big]\big[a_2^2(a_3-a_2)^2\big]\big[a_2^2(a_3-a_1)^4(a_2-a_1)^2\big]a_3^2
\le\tfrac{33}2|n|^9\cdot\tfrac{a_3^2}4\cdot\tfrac{a_3^4}{16}\cdot a_3^8\cdot a_3^2=\tfrac{33}{128}|n|^9a_3^{16},$$
using $u(a_3-u)\le a_3^2/4$ ($u=a_1,a_2$) and $a_2,a_3-a_1,a_2-a_1<a_3$. With
$t^2>\frac12a_3b_1$,
$$Y>\frac{1.7\cdot128}{2\cdot33}\cdot\frac{b_1}{|n|^9a_3^{15}}>\frac{b_1}{|n|^9a_3^{15}}\ge b_1^{1/10},\tag{3.5}$$
the last step because $b_1^{9/10}>(a_3^{17}|n|^{10})^{9/10}\ge a_3^{15}|n|^9$.

*Upper bound for $X$.* As $a_3-a_1\ge2$, the denominator of $X$ is at least
$4n^6a_3^2$; and $t^2\le a_3b_1+|n|$ gives $t^2/(a_3|n|^3)\le b_1+\frac17$.
Hence
$$X\le\tfrac{1.7}4\big(b_1+\tfrac17\big)^2<b_1^2.\tag{3.6}$$
Since $33N\Upsilon>1$, $X>Y>b_1^{1/10}>1$, so $\log X>0$ and
$0<\log(33N\Upsilon)=\log X-\log Y<\log X$. Thus $1<\lambda<2$ and by (3.5),
(3.6)
$$2-\lambda=\frac{\log Y}{\log X}>\frac{\frac1{10}\log b_1}{2\log b_1}=\frac1{20}.\tag{3.7}$$

*Step 4 (comparison).* Theorem 3.1 and (3.2) give
$(130N\Upsilon)^{-1}q^{-\lambda}<a_3|n|/(a_1z^2)$. Substituting $q=a_1a_2tz$,
$$z^{2-\lambda}<130N\Upsilon(a_1a_2t)^\lambda\frac{a_3|n|}{a_1}=130a_2a_3t^2|n|\Upsilon(a_1a_2t)^\lambda\le130a_1^2a_2^3a_3t^4|n|\Upsilon=:\Omega,$$
because $\lambda<2$ and $a_1a_2t\ge1$. By (3.4),
$a_1^2a_2^6a_3(a_3-a_1)^3<a_3^{12}$ and $t^4<(2a_3b_1)^2$,
$$\Omega<65a_1^2a_2^6a_3(a_3-a_1)^3n^4t^4<260\,a_3^{14}n^4b_1^2<b_1^3,$$
the last step because $b_1>a_3^{17}|n|^{10}\ge343a_3^{14}n^4$. With (3.7) and
$z\ge1$: $\frac1{20}\log z\le(2-\lambda)\log z<3\log b_1$, so $z<b_1^{60}$.
Finally $b_2=(z^2-n)/a_3<(b_1^{120}+b_1)/7<b_1^{120}$. $\blacksquare$

**Corollary 3.3.** Let $a<b<c$ be positive integers and $d<e$ elements of
$\mathcal N_n(a,b,c)$ with $d>(9c)^{17}(9|n|)^{10}$. Then $e<d^{120}$.
With $H=\max\{c,(10|n|)^6\}$ the hypothesis on $d$ holds whenever $d>H^{22}$;
if $n=1$ it holds whenever $d>9^{27}c^{17}$, in particular whenever
$d>c^{71}$.

*Proof.* Apply Proposition 3.2 to $a_1=9a<a_2=9b<a_3=9c$, $b_1=d<b_2=e$ and the
nonzero integer $9n$ in place of $n$: for each label $\ell\in\{a,b,c\}$ and
$w\in\{d,e\}$, $(9\ell)w+9n=9(\ell w+n)$ is a square, and $a_3=9c\ge27\ge7$
(as $c\ge3$). Its size condition is
$d>(9c)^{17}(9|n|)^{10}$ and its conclusion is $e<d^{120}$.

Since $c\le H$, $|n|^{10}\le n^{12}\le(H/10^6)^2$ and $H\ge10^6$,
$$(9c)^{17}(9|n|)^{10}=9^{27}c^{17}|n|^{10}<10^{27}H^{17}\cdot\frac{H^2}{10^{12}}=10^{15}H^{19}\le H^{22}.$$
If $n=1$, the condition reads $d>9^{27}c^{17}$; as $c\ge3$,
$9^{27}=3^{54}\le c^{54}$, so $d>c^{71}$ suffices. $\blacksquare$

---

## 4. Theorem 1

We prove the bound $13$ in both parts; since $13<15<19$ this gives (a) with
$19$ and (b) with $15$ as well. (A shorter chain giving $19$ and $15$ directly
is recorded in Remark 4.3.)

**Proposition 4.1 (Theorem 1(a) with 13).** Let $H=\max\{c,(10|n|)^6\}$. At
most $13$ elements of $\mathcal N_n(a,b,c)$ exceed $H$.

*Proof.* Suppose there are at least $14$, and let $x_1<\dots<x_{14}$ be the $14$
smallest. For $i<j<k$, Corollary 2.3(a) applies to $x_i<x_j<x_k$ (since
$x_i>H$ gives $ax_i\ge x_i>10^6n^6\ge2|n|$) and gives
$x_k>8x_i^3x_j/(9n^6c)$. As $n^6\le10^{-6}H$ and $c\le H$,
$9n^6c\le9\cdot10^{-6}H^2<8H^2$, hence
$$x_k>\frac{x_i^3x_j}{H^2}\qquad(1\le i<j<k\le14).\tag{4.1}$$
From $x_1,x_2>H$, applying (4.1) to consecutive triples:
$x_3>H^{3+1-2}=H^2$, $x_4>H^{3+2-2}=H^3$, $x_5>H^{6+3-2}=H^7$,
$x_6>H^{9+7-2}=H^{14}$, $x_7>H^{21+14-2}=H^{33}$.
Put $d=x_7$. Then $d>H^{33}>H^{22}$, so Corollary 3.3 gives
$$x_j<d^{120}\qquad(8\le j\le14).\tag{4.2}$$
Also $H^2<d^{2/33}<d^{1/10}$, so (4.1) gives
$x_k>x_i^3x_j\,d^{-1/10}$ for $7\le i<j<k$. Starting from $x_7=d$, $x_8>d$:
$$x_9>d^{3+1-0.1}=d^{3.9},\ x_{10}>d^{3+3.9-0.1}=d^{6.8},\ x_{11}>d^{11.7+6.8-0.1}=d^{18.4},\ x_{12}>d^{20.4+18.4-0.1}=d^{38.7},$$
$$x_{13}>d^{55.2+38.7-0.1}=d^{93.8},\qquad x_{14}>d^{116.1+93.8-0.1}=d^{209.8}.$$
(Each step uses $x_k>x_{k-2}^3x_{k-1}d^{-0.1}$ and the bounds already obtained,
all exponents being positive and $d>1$.) Since $d^{209.8}>d^{120}$, this
contradicts (4.2) for $j=14$. $\blacksquare$

**Proposition 4.2 (Theorem 1(b) with 13).** If $n=1$, at most $13$ elements
of $\mathcal N_1(a,b,c)$ exceed $c$.

*Proof.* Suppose there are at least $14$ and let $x_1<\dots<x_{14}$ be the $14$
smallest. Corollary 2.3(b) gives, for $i<j<k$,
$$x_k>\frac{64x_i^3x_j}{9c}>\frac{7x_i^3x_j}c.\tag{4.3}$$
From $x_1,x_2>c$, applying (4.3) to consecutive triples:
$x_3>7c^3$, $x_4>7\cdot c^3\cdot7c^3/c=7^2c^5$,
$x_5>7\cdot7^3c^9\cdot7^2c^5/c=7^6c^{13}$,
$x_6>7\cdot7^6c^{15}\cdot7^6c^{13}/c=7^{13}c^{27}$,
$x_7>7\cdot7^{18}c^{39}\cdot7^{13}c^{27}/c=7^{32}c^{65}$.
Put $d=x_7$. Since $7^{32}=2401^8>10^{27}>9^{27}$ and $c^{65}\ge c^{17}$, we have
$d>9^{27}c^{17}$, so Corollary 3.3 gives $x_j<d^{120}$ for $8\le j\le14$.
Moreover $d>c^{65}$ gives $c<d^{1/65}<d^{1/10}$, so (4.3) yields
$x_k>x_i^3x_jd^{-1/10}$ for $7\le i<j<k$, and the computation in the proof of
Proposition 4.1 gives $x_{14}>d^{209.8}>d^{120}$, a contradiction.
$\blacksquare$

**Remark 4.3 (the constants 19 and 15 by a cruder chain).** Using only
consecutive triples: in (a), $x_{k+2}>x_kx_{k+1}$ (Corollary 2.3(a)) gives,
from $x_1,x_2>H$, the Fibonacci exponents $x_3>H^2,x_4>H^3,\dots,x_9>H^{34}$;
with $d=x_9>H^{22}$ and $x_{10}>d$ the same recursion gives
$x_{20}>d^{144}>d^{120}$, so at most $19$ elements exceed $H$. In (b),
$x_{k+2}>x_k^2x_{k+1}$ (Corollary 2.3(b)) gives exponents
$1,1,3,5,11,21,43,85$, so $d=x_8>c^{85}\ge c^{71}$; then $x_9>d$ and the same
recursion gives $x_{16}>d^{171}>d^{120}$, so at most $15$ elements exceed $c$.

**Proof of Theorem 1.** Propositions 4.1 and 4.2 give (a) and (b) with $13$,
hence also with $19$ and $15$. $\blacksquare$

---

## 5. Theorem 2

### 5.1 Part (i)

Suppose $G_1$ contains $K_{16,16}$, with parts $A=\{a_1<\dots<a_{16}\}$ and
$B=\{b_1<\dots<b_{16}\}$; these are disjoint sets of positive integers and
$a_ib_j+1$ is a square for all $i,j$. As $a_3\ne b_3$ we may assume, after
exchanging $A$ and $B$, that $a_3<b_3$. The $14$ integers $b_3<\dots<b_{16}$
exceed $a_3$ and lie in $\mathcal N_1(a_1,a_2,a_3)$, contradicting
Proposition 4.2. Since $K_{18,18}$ contains $K_{16,16}$, $G_1$ does not contain
$K_{18,18}$ either. A Diophantine graph is (isomorphic to) some $D(V)$, which
is a subgraph of $G_1$, and a subgraph of a subgraph is a subgraph; so no
Diophantine graph contains $K_{16,16}$. In particular $K_{t,t}$ is not a
subgraph of any Diophantine graph for $t\ge16$, and the answer to Problem 6.5
is negative. $\blacksquare$

### 5.2 Residues modulo a prime

**Lemma 5.1.** Let $p$ be an odd prime not dividing $n$, and let
$U,V\subseteq\mathbb F_p$ be such that $uv+n$ is a square in $\mathbb F_p$
($0$ allowed) for all $u\in U$, $v\in V$. Then $|U|\,|V|\le16p$.

*Proof.* Let $\chi$ be the quadratic character of $\mathbb F_p$, $\chi(0)=0$.
Let $U^*=U\setminus\{0\}$, $V^*=V\setminus\{0\}$, $r=|U^*|$, $s=|V^*|$. If
$r=0$ then $|U|\le1$ and $|U||V|\le p$; similarly if $s=0$. Assume $r,s\ge1$.

*Identity.* For distinct $v,v'\in\mathbb F_p^*$,
$$\sum_{u\in\mathbb F_p}\chi\big((uv+n)(uv'+n)\big)=-\chi(vv').\tag{5.1}$$
The term with $u_0=-n/v$ is $0$. For $u\ne u_0$ the term is $\chi(w)$ with
$w=(uv'+n)/(uv+n)$, because $\chi(\alpha\beta)=\chi(\beta/\alpha)$ for
$\alpha\ne0$. The map $u\mapsto w$ is a bijection from
$\mathbb F_p\setminus\{u_0\}$ onto $\mathbb F_p\setminus\{v'/v\}$: it is
injective ($w(v u+n)=v'u+n$ determines $u=n(1-w)/(wv-v')$ when $wv\ne v'$),
it never takes the value $v'/v$ (that would force $n v'/v=n$, i.e. $v=v'$), and
for each $w\ne v'/v$ the value $u=n(1-w)/(wv-v')$ satisfies
$uv+n=n(v-v')/(wv-v')\ne0$ and maps to $w$. Hence the sum equals
$\sum_{w\ne v'/v}\chi(w)=-\chi(v'/v)=-\chi(vv')$.

*Second moment.* For $u\in\mathbb F_p$ let $W(u)=\sum_{v\in V^*}\chi(uv+n)$.
For $v\ne0$, $\sum_u\chi(uv+n)^2=p-1$ since $uv+n=0$ for exactly one $u$. By
(5.1),
$$\sum_{u\in\mathbb F_p}W(u)^2=s(p-1)-\sum_{v\ne v'\in V^*}\chi(v)\chi(v')=sp-\Big(\sum_{v\in V^*}\chi(v)\Big)^2\le sp.\tag{5.2}$$

*Conclusion.* Let $S=\sum_{u\in U^*}W(u)=\sum_{u\in U^*,v\in V^*}\chi(uv+n)$.
Each term is $0$ or $1$, and it is $0$ only when $uv=-n$; this happens for at
most one $v$ per $u$ and one $u$ per $v$, so for at most
$\min(r,s)\le\sqrt{rs}$ pairs. Hence $S\ge rs-\sqrt{rs}$. By Cauchy–Schwarz and
(5.2), $S\le\sqrt r\,(\sum_uW(u)^2)^{1/2}\le\sqrt{rsp}$. So
$\sqrt{rs}-1\le\sqrt p$, $rs\le(1+\sqrt p)^2\le4p$, and
$|U||V|\le(r+1)(s+1)\le4rs\le16p$. $\blacksquare$

### 5.3 The larger sieve and the primes

**Lemma 5.2 (Gallagher's larger sieve).** Let $T\ge2$ be an integer,
$S\subseteq\{1,\dots,T\}$ nonempty, and $\mathcal P$ a finite set of primes.
For $p\in\mathcal P$ let $\nu(p)$ be the number of residue classes modulo $p$
meeting $S$. If $\sum_{p\in\mathcal P}\frac{\log p}{\nu(p)}>\log T$, then
$$|S|\le\frac{\sum_{p\in\mathcal P}\log p-\log T}{\sum_{p\in\mathcal P}\frac{\log p}{\nu(p)}-\log T}.$$

*Proof.* For $p\in\mathcal P$ and a class $h$ let
$Z(p,h)=\#\{s\in S:s\equiv h\bmod p\}$. By Cauchy–Schwarz over the $\nu(p)$
classes meeting $S$,
$|S|^2/\nu(p)\le\sum_hZ(p,h)^2=|S|+\#\{(s,s')\in S^2:s\ne s',\ p\mid s-s'\}$.
Multiply by $\log p$ and sum over $\mathcal P$. For $s\ne s'$ the product of the
distinct primes of $\mathcal P$ dividing $s-s'$ is at most $|s-s'|<T$, so
$$|S|^2\sum_{p\in\mathcal P}\frac{\log p}{\nu(p)}\le|S|\sum_{p\in\mathcal P}\log p+(|S|^2-|S|)\log T.$$
Dividing by $|S|$ and rearranging gives the claim. $\blacksquare$

**Lemma 5.3 (Chebyshev-type bounds).** Let $\theta(x)=\sum_{p\le x}\log p$.
Then $\theta(x)<x\log4$ for all real $x\ge1$, and $\theta(x)\ge x/2$ for all
real $x\ge10^4$.

*Proof.* *Upper bound.* As $\theta(x)=\theta(\lfloor x\rfloor)$ it suffices to
treat integers $m\ge1$, by induction. For $m=1,2$ it is clear. For even
$m\ge4$, $\theta(m)=\theta(m-1)$. For $m=2k+1$, $k\ge1$, every prime $p$ with
$k+2\le p\le2k+1$ divides $\binom{2k+1}{k}=\frac{(2k+1)!}{k!(k+1)!}$, and
$\binom{2k+1}k\le4^k$ because it appears twice in the expansion of
$(1+1)^{2k+1}$. So $\theta(2k+1)-\theta(k+1)\le k\log4$ and, by induction,
$\theta(2k+1)<(k+1)\log4+k\log4$.

*Lower bound.* Let $\psi(x)=\sum_{p^k\le x,k\ge1}\log p=\sum_{k\ge1}\theta(x^{1/k})$.
By Legendre's formula, the exponent of $p$ in $\binom{2m}m$ is
$\sum_{k\ge1,p^k\le2m}(\lfloor2m/p^k\rfloor-2\lfloor m/p^k\rfloor)$, each term
being $0$ or $1$; hence $\log\binom{2m}m\le\psi(2m)$. Also
$\binom{2m}m\ge4^m/(2m)$, since $\binom{2m}m$ is the largest of the $2m$ numbers
$2,\binom{2m}1,\dots,\binom{2m}{2m-1}$, whose sum is $4^m$. For real $x\ge2$ and
$m=\lfloor x/2\rfloor\ge1$: $\psi(x)\ge\psi(2m)\ge2m\log2-\log(2m)\ge(x-2)\log2-\log x$.
Since $\theta(x^{1/k})=0$ for $k>\log x/\log2$, the upper bound gives
$$\psi(x)-\theta(x)=\sum_{2\le k\le\log x/\log2}\theta(x^{1/k})\le\theta(x^{1/2})+\frac{\log x}{\log2}\theta(x^{1/3})\le x^{1/2}\log4+2x^{1/3}\log x.$$
Hence $\theta(x)-x/2\ge g(x):=(\log2-\frac12)x-2\log2-\log x-x^{1/2}\log4-2x^{1/3}\log x$.
Now $g(10^4)>1931-2-10-139-397>0$, and for $x\ge10^4$
$$g'(x)=\log2-\tfrac12-\tfrac1x-\tfrac{\log2}{x^{1/2}}-\tfrac{2\log x}{3x^{2/3}}-\tfrac2{x^{2/3}}>0.193-0.0001-0.0070-0.0133-0.0044>0,$$
each subtracted term being decreasing on $[10^4,\infty)$. So $g>0$ on
$[10^4,\infty)$. $\blacksquare$

### 5.4 Part (ii)

**Proposition 5.4.** Let $K=102400$ $(=320^2)$, $n\neq0$, $T=(10|n|)^6$,
$L=\log(2+|n|)$, and let $A',B'\subseteq\{1,\dots,T\}$ be nonempty with $a'b'+n$
a square for all $(a',b')\in A'\times B'$. Then $\min\{|A'|,|B'|\}\le\frac13KL$.

*Proof.* We have $L\ge\log3>1$ and
$$6L\le\log T\le19L,\tag{5.3}$$
because $10|n|\ge2+|n|$ and $\log(10|n|)\le\log10+L\le(\frac{\log10}{\log3}+1)L<3.1L$.

Let $Q=KL^2\ (\ge K>10^4)$ and $\mathcal P=\{p\le Q\text{ prime}: p\nmid2n\}$.
For $p\in\mathcal P$ let $A'_p,B'_p\subseteq\mathbb F_p$ be the sets of
residues of $A',B'$, of sizes $r_p,s_p\ge1$. For $u\in A'_p,v\in B'_p$ pick
$a'\equiv u$, $b'\equiv v$ in $A',B'$; since $a'b'+n$ is a square, $uv+n$ is a
square in $\mathbb F_p$. By Lemma 5.1, $r_ps_p\le16p$, so
$\frac1{r_p}+\frac1{s_p}\ge\frac2{\sqrt{r_ps_p}}\ge\frac1{2\sqrt p}$.

By Lemma 5.3, $\sum_{p\le Q}\frac{\log p}{\sqrt p}\ge\frac{\theta(Q)}{\sqrt Q}\ge\frac{\sqrt Q}2$.
The primes $p\le Q$ not in $\mathcal P$ divide $2n$; there are at most
$\log(2|n|)/\log2\le2L/\log2<3L$ of them (as $2|n|\le(2+|n|)^2$), and
$\log u/\sqrt u\le 2/e<1$ for $u>0$. Hence
$$\sum_{p\in\mathcal P}\log p\Big(\frac1{r_p}+\frac1{s_p}\Big)\ge\frac12\Big(\frac{\sqrt Q}2-3L\Big)=\Big(\frac{\sqrt K}4-\frac32\Big)L=78.5L>76L\ge4\log T$$
by (5.3). So one of $\sum_{\mathcal P}\frac{\log p}{r_p}$,
$\sum_{\mathcal P}\frac{\log p}{s_p}$ exceeds $2\log T$; by symmetry the first.
Lemma 5.2 with $S=A'$, $\nu(p)=r_p$ (and $T\ge10^6\ge2$) gives, using Lemma
5.3 and (5.3),
$$|A'|\le\frac{\theta(Q)-\log T}{2\log T-\log T}\le\frac{\theta(Q)}{\log T}<\frac{Q\log4}{6L}<\frac{2KL^2}{6L}=\frac13KL.\qquad\blacksquare$$

**Proof of Theorem 2(ii).** Let $K=102400$, $C_0=\frac K3+19=34152.33\ldots<34153$,
$T=(10|n|)^6$, $L=\log(2+|n|)>1$. If $\min\{|A|,|B|\}\le22$ we are done since
$22<34153\le34153L$. Assume $|A|,|B|\ge23$ and write $A=\{a_1<a_2<\dots\}$,
$B=\{b_1<b_2<\dots\}$. For any three elements $u_1<u_2<u_3$ of one set, every
element of the other set lies in $\mathcal N_n(u_1,u_2,u_3)$ (whether or not
$A,B$ overlap). By symmetry assume $a_3\le b_3$.

First, $a_3\le T$: otherwise $\max\{a_3,(10|n|)^6\}=a_3$ and the $\ge20$
elements $b_4<b_5<\dots$ exceed $b_3\ge a_3$ and lie in
$\mathcal N_n(a_1,a_2,a_3)$, contradicting Theorem 1(a). Hence
$\max\{a_3,T\}=T$ and by Theorem 1(a) at most $19$ elements of $B$ exceed $T$;
so $B'=B\cap[1,T]$ has at least $|B|-19\ge4$ elements, which are the smallest
elements of $B$, so $b_3\le T$. Theorem 1(a) for $(b_1,b_2,b_3)$ now shows that
at most $19$ elements of $A$ exceed $T$, so $A'=A\cap[1,T]$ has at least
$|A|-19\ge4$ elements. Proposition 5.4 applies to $A',B'$:
$$\min\{|A|,|B|\}\le\min\{|A'|,|B'|\}+19\le\tfrac13KL+19\le C_0L<34153\log(2+|n|).\qquad\blacksquare$$

### 5.5 Part (iii)

Let $V$ be a set of $m$ positive integers and $e$ the number of edges of
$D(V)$. For $v\in V$ let $S_v$ be the set of neighbours of $v$ in $D(V)$ that
are smaller than $v$, and $d_v=|S_v|$, so $e=\sum_vd_v$. If $\{a<b<c\}\subseteq S_v$
then $v>c$ and $v\in\mathcal N_1(a,b,c)$; by Theorem 1(b) each $3$-subset of
$V$ lies in $S_v$ for at most $15$ vertices $v$. Hence
$\sum_v\binom{d_v}3\le15\binom m3\le\frac{15}6m^3$. For every integer $d\ge0$,
$(d-2)_+^3\le d(d-1)(d-2)=6\binom d3$ (both sides vanish for $d\le2$). So
$\sum_v(d_v-2)_+^3\le15m^3$ and by Hölder's inequality
$$e=\sum_vd_v\le2m+\sum_v(d_v-2)_+\le2m+m^{2/3}\Big(\sum_v(d_v-2)_+^3\Big)^{1/3}\le2m+15^{1/3}m^{5/3}.$$
For the chromatic number apply this to every nonempty $W\subseteq V$, $|W|=w$:
$D(W)$ has at most $2w+15^{1/3}w^{5/3}$ edges, hence a vertex of degree at most
$4+2\cdot15^{1/3}w^{2/3}\le4+5m^{2/3}$ (as $2\cdot15^{1/3}<4.94$). So every
nonempty induced subgraph of $D(V)$ has a vertex of degree at most
$k=\lfloor4+5m^{2/3}\rfloor$. Removing such vertices one at a time orders $V$
so that each vertex has at most $k$ neighbours among the vertices removed after
it; colouring greedily in the reverse order uses at most
$k+1\le5+5m^{2/3}$ colours. A Diophantine graph on $m$ vertices is a graph
$D(V)$ with $|V|=m$, so both bounds hold for it. $\blacksquare$

---

## 6. Theorem 3

**Lemma 6.1 (Pell's equation).** If $b>1$ is an integer that is not a square,
there are positive integers $U,V$ with $U^2-bV^2=1$.

*Proof.* Let $\omega=\sqrt b$, irrational and $>1$. For every integer $Q\ge1$
there are integers $x,y$ with $1\le y\le Q$ and $|x-y\omega|<1/Q$: two of the
$Q+1$ numbers $\{y\omega\}$, $0\le y\le Q$, lie in one of the $Q$ intervals
$[j/Q,(j+1)/Q)$, say for $y'<y''$; take $y=y''-y'$,
$x=\lfloor y''\omega\rfloor-\lfloor y'\omega\rfloor$. Let $E$ be the set of
integer pairs $(x,y)$ with $y\ge1$ and $|x-y\omega|<1/y$. $E$ is infinite:
given a finite $F\subseteq E$ choose $Q$ with $1/Q<|x-y\omega|$ for all
$(x,y)\in F$ (possible as $\omega$ is irrational); the pair just constructed
lies in $E\setminus F$. For $(x,y)\in E$, $x>y\omega-1>0$ and
$0<|x^2-by^2|=|x-y\omega|(x+y\omega)<\frac1y(2y\omega+\frac1y)\le2\omega+1$.
So some nonzero integer $k$ equals $x^2-by^2$ for infinitely many pairs of $E$,
and among these there are two distinct pairs $(x_1,y_1)\ne(x_2,y_2)$ with
$x_1\equiv x_2$, $y_1\equiv y_2\pmod{|k|}$. Put $X=(x_1x_2-by_1y_2)/k$ and
$Y=(x_2y_1-x_1y_2)/k$; these are integers since
$x_1x_2-by_1y_2\equiv x_1^2-by_1^2\equiv0$ and $x_2y_1-x_1y_2\equiv0\pmod{|k|}$.
Moreover $X+Y\omega=(x_1+y_1\omega)(x_2-y_2\omega)/k$, so
$X^2-bY^2=(x_1^2-by_1^2)(x_2^2-by_2^2)/k^2=1$. If $Y=0$ then $X=\pm1$ and
$(x_1+y_1\omega)(x_2-y_2\omega)=\pm(x_2+y_2\omega)(x_2-y_2\omega)$, so
$x_1+y_1\omega=\pm(x_2+y_2\omega)$; positivity and irrationality force
$(x_1,y_1)=(x_2,y_2)$, excluded. So $U=|X|$, $V=|Y|$ work. $\blacksquare$

**Proof of Theorem 3.** Let $p=|n|\ge1$, $b=(p+1)^2-n$, $d=p^2-n$.

*$b\ge3$ and $b$ is not a square.* Since $n\le p$,
$b\ge(p+1)^2-p=p^2+p+1\ge3$; in particular $1\ne b$. If $b=q^2$ with $q\ge0$,
then $n=(p+1-q)(p+1+q)$; as $n\ne0$, $q\ne p+1$, so
$|n|\ge p+1+q\ge p+1>|n|$, absurd.

*A starting solution.* Expanding,
$$bd+n=\big((p+1)^2-n\big)(p^2-n)+n=p^2(p+1)^2-2np(p+1)+n^2=\big(p(p+1)-n\big)^2=(p+d)^2.$$
So $(X_0,Y_0)=(p+d,\,p)$ satisfies $X_0^2-bY_0^2=bd+n-bp^2=n(1-b)$, with
$X_0=p^2+p-n\ge p^2\ge1$ and $Y_0=p\ge1$.

*The family.* By Lemma 6.1 pick $U,V\ge1$ with $U^2-bV^2=1$ and define
$(X_{k+1},Y_{k+1})=(UX_k+bVY_k,\ VX_k+UY_k)$. All $X_k,Y_k$ are positive
integers, $Y_{k+1}\ge X_k+Y_k>Y_k$, and
$X_{k+1}^2-bY_{k+1}^2=(U^2-bV^2)(X_k^2-bY_k^2)=n(1-b)$. Put $w_k=Y_k^2-n$. Then
$(w_k)$ is strictly increasing and unbounded, $1\cdot w_k+n=Y_k^2$ and
$bw_k+n=bY_k^2-n(b-1)=X_k^2$. Hence for every $k$ with $w_k>b$, $w_k$ is a
positive integer different from $1$ and $b$ and adjacent to both in $G_n$.
There are infinitely many such $k$, so $1$ and $b$ have infinitely many common
neighbours larger than both.

For every $n$ these common neighbours exceed $\max\{b,(10|n|)^6\}$ for all
large $k$, so with two labels $1<b$ the number of such elements is unbounded:
the conclusion of Theorem 1 fails for two labels. (For $n=1$: $b=3$,
$(U,V)=(2,1)$, common neighbours $8,120,1680,\dots$) $\blacksquare$

---

## 7. What was checked by computation (the external script)

The proofs above are complete without computation. The external script and
the data file `pell_summary.json` that it reads are kept with the finding, in
its `evidence` folder, and are not part of the Lean package. The external script
checks selected numerical inequalities, not every one that occurs above, and some
of them only at sample points. Among them are the exponent chains of Section 4; for
Section 3, the constant comparisons $1.7\cdot128/(2\cdot33)>1$ and $260<343$, and,
at $123$ sample parameter sets $(a_1,a_2,a_3,n,b_1)$ only, $N>M^9$, (3.4),
$Y>b_1^{1/10}$, $X<b_1^2$, $\Omega<b_1^3$ and $2-\lambda>\frac1{20}$; and, for
Section 5, several constants, $g(10^4)>1383$, $g'(10^4)>0.1682$,
$\theta(x)\ge x/2$ on $[10^4,2\cdot10^6]$ and
$\theta(x)<x\log4$ on $[1,2\cdot10^6]$, where logarithms, roots and $\theta$ are
computed in binary64 floating point. It also checks the algebraic identities (3.1), (3.3) and the identity of
Theorem 3 symbolically, Lemma 5.1 exhaustively for all odd primes $p\le23$ and
all $n\not\equiv0$, and Lemmas 2.1–2.2 on $1500$ pseudorandom real configurations and on
the $14$ grids with $ax+n>0$ among the $20$ integer grids with all nine entries
squares, $1\le|n|\le8$, labels $\le10^4$. The other six have $ax+n=0$, so that
neither lemma applies to them; on the $14$ eligible grids the largest ratio of
$D^2$ to an applicable bound rounds to $1.14\cdot10^{-3}$. In the $1500$
pseudorandom configurations the labels $a,b,c,x,y,z$ are generated as binary64
numbers and from then on taken as the exact rational numbers they represent:
$ij+n$, the hypotheses and the bounds of Lemma 2.2, (2.1) and (2.2) are computed
in exact rational arithmetic; only then are the radicands and the bounds rounded,
and the square roots, $D$ and the ratio of $D^2$ to the bound are computed in
floating point with $80$ decimal digits. There $|D|$
exceeds $10^{-60}$ times the product of the three diagonal entries, and each
ratio is less than $1$. (The program carries
the list of the $20$ grids and does not repeat the enumeration.) For each $n$
with $1\le|n|\le20$ it also computes the three smallest common neighbours $x$ of
$1$ and $(|n|+1)^2-n$ with $1\le\sqrt{x+n}\le10000$; there are at least three for
each of these $n$. (The range leaves out $x+n=0$, that is $x=|n|$ with $n<0$,
which is a further common neighbour exactly for $n=-6$ and $n=-13$ among these $n$.)
An exact search over all $1\le|n|\le8$ and all triples $a<b<c\le300$ of
$\mathcal N_n(a,b,c)\cap[1,10^{60}]$ (for each pair $a<b$, all solutions of
$X^2-abY^2=-na(b-a)$ with $X=a\sqrt{bx+n}$, $Y=\sqrt{ax+n}$: for nonsquare $ab$,
class representatives by continued fractions and the remaining class members by
the fundamental unit; for $ab=m^2$, where there is neither a periodic continued
fraction nor a fundamental unit, the equation is the finite divisor problem
$(X-mY)(X+mY)=-na(b-a)$; agreement with brute force for all $x\le10^6$) found at most
$2$ elements above $c$ and at most $1$ above $\max\{c,(10|n|)^6\}$ for every
triple; the external script re-checks each of the $66\,623$ recorded elements above
$c$ exactly and recomputes these maxima. For $ab=m^2$ the right side
$-na(b-a)$ is not $0$ and $X+mY>0$, so $X=(u+v)/2$ and $Y=(v-u)/(2m)$ for one of
the finitely many factorizations $uv=-na(b-a)$ with $v>0$. The external script runs
through all of them for the $401$ pairs $a<b\le300$ with $ab$ a square and all
$1\le|n|\le8$: every positive integer $x$ obtained is at most $368$, and the elements above the largest
label that arise for triples containing such a pair are exactly the $36$
recorded for those triples. This search is evidence only; the
theorems do not depend on it.

## References

* [Be] M. A. Bennett, On the number of solutions of simultaneous Pell
  equations, J. reine angew. Math. 498 (1998), 173–199.
* [BHP] G. Batta, L. Hajdu, A. Pongrácz, On Diophantine graphs,
  arXiv:2410.20120; J. London Math. Soc., doi:10.1112/jlms.70163.
* [Ga] P. X. Gallagher, A larger sieve, Acta Arith. 18 (1971), 77–81.
* [TY] K. M. Tsang, C. H. Yip, Bipartite Diophantine tuples and their
  applications, arXiv:2512.03441.
