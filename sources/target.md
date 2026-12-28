# Target statement

## The published question

Batta, Hajdu and Pongrácz, *On Diophantine graphs* (arXiv:2410.20120;
J. London Math. Soc., doi:10.1112/jlms.70163), Section 6, verbatim:

> **Problem 6.5.** Is $K_{t,t}$ a subgraph of a Diophantine graph for all $t \in \mathbb N$?

In that paper, for a finite set $V$ of positive integers, the induced
Diophantine graph $D(V)$ has vertex set $V$, two numbers of $V$ being joined
by an edge if and only if their product increased by one is a square; a finite
graph is a *Diophantine graph* if it is isomorphic to some $D(V)$.

## Definitions

Throughout, $n$ denotes a nonzero integer. A *square* means the square of an
integer, so $0$ counts as a square; $\log$ is the natural logarithm.

* $G_n$ is the simple graph whose vertex set is the set of all positive
  integers, in which two distinct positive integers $u,v$ are adjacent exactly
  when $uv+n$ is a square.
* A *common neighbour* of a set of vertices is a vertex adjacent to every
  vertex of the set.
* $G_1$ is called the Diophantine graph on the positive integers. For a finite
  set $V$ of positive integers, $D(V)$ is the subgraph of $G_1$ induced on
  $V$; a *Diophantine graph on $m$ vertices* is a graph $D(V)$ with $|V|=m$.
* For positive integers $s,t$, $K_{s,t}$ is the complete bipartite graph with
  parts of sizes $s$ and $t$; a graph *contains* $K_{s,t}$ if it has a
  subgraph, not necessarily induced, isomorphic to $K_{s,t}$.
* For positive integers $a<b<c$,
  $$\mathcal N_n(a,b,c)=\{x\in\mathbb Z_{>0}:\ ax+n,\ bx+n,\ cx+n\ \text{are all squares}\}.$$
  The elements of $\mathcal N_n(a,b,c)$ larger than $c$ are exactly the common
  neighbours of $a,b,c$ in $G_n$ that are larger than $c$.
* The *chromatic number* of a graph is the least number of colours in a
  colouring that gives adjacent vertices different colours.

## Claims

**Theorem 1.** Let $n$ be a nonzero integer and $a<b<c$ positive integers.

* (a) At most $19$ elements of $\mathcal N_n(a,b,c)$ exceed $\max\{c,(10|n|)^6\}$.
* (b) If $n=1$, at most $15$ elements of $\mathcal N_1(a,b,c)$ exceed $c$.
* Moreover, in both (a) and (b) the number $13$ may be put in place of $19$
  and of $15$.

**Theorem 2.**

* (i) $G_1$ does not contain $K_{16,16}$ (in particular it does not contain
  $K_{18,18}$); hence no Diophantine graph contains $K_{16,16}$, and the answer
  to Problem 6.5 of Batta, Hajdu and Pongrácz is negative.
* (ii) For every nonzero integer $n$ and all finite nonempty sets $A,B$ of
  positive integers, not necessarily disjoint, such that $ab+n$ is a square
  for every $a\in A$ and $b\in B$,
  $$\min\{|A|,|B|\}\le 34153\,\log(2+|n|).$$
* (iii) Every Diophantine graph on $m$ vertices has at most
  $2m+15^{1/3}m^{5/3}$ edges and chromatic number at most $5+5m^{2/3}$.

**Theorem 3.** For every nonzero integer $n$, the two distinct positive
integers $1$ and $(|n|+1)^2-n$ have infinitely many common neighbours in
$G_n$, and in particular infinitely many common neighbours larger than both.
Thus the conclusion of Theorem 1 fails for every $n$ if the three labels
$a<b<c$ are replaced by two labels.

## Single-string form of the claim (verbatim)

Throughout, n denotes a nonzero integer. A square means the square of an integer, so 0 counts as a square; log is the natural logarithm. G_n is the simple graph whose vertex set is the set of all positive integers, in which two distinct positive integers u, v are adjacent exactly when uv + n is a square. A common neighbour of a set of vertices is a vertex adjacent to every vertex of the set. G_1 is called the Diophantine graph on the positive integers. For a finite set V of positive integers, D(V) is the subgraph of G_1 induced on V; a Diophantine graph on m vertices is a graph D(V) with |V| = m. For positive integers s, t, K_{s,t} is the complete bipartite graph with parts of sizes s and t; a graph contains K_{s,t} if it has a subgraph, not necessarily induced, isomorphic to K_{s,t}. For positive integers a < b < c define N_n(a,b,c) as the set of positive integers x such that ax + n, bx + n and cx + n are all squares. The elements of N_n(a,b,c) larger than c are exactly the common neighbours of a, b, c in G_n that are larger than c. The chromatic number of a graph is the least number of colours in a colouring that gives adjacent vertices different colours. Problem 6.5 of Batta, Hajdu and Pongracz asks: is K_{t,t} a subgraph of some Diophantine graph for every positive integer t?

Theorem 1. Let n be a nonzero integer and a < b < c positive integers. (a) At most 19 elements of N_n(a,b,c) exceed max{c, (10|n|)^6}. (b) If n = 1, at most 15 elements of N_1(a,b,c) exceed c. Moreover, in both (a) and (b) the number 13 may be put in place of 19 and of 15. Theorem 2. (i) G_1 does not contain K_{16,16} (in particular it does not contain K_{18,18}); hence no Diophantine graph contains K_{16,16}, and the answer to Problem 6.5 of Batta, Hajdu and Pongracz is negative. (ii) For every nonzero integer n and all finite nonempty sets A, B of positive integers, not necessarily disjoint, such that ab + n is a square for every a in A and b in B, min{|A|, |B|} <= 34153 log(2 + |n|). (iii) Every Diophantine graph on m vertices has at most 2m + 15^{1/3} m^{5/3} edges and chromatic number at most 5 + 5 m^{2/3}. Theorem 3. For every nonzero integer n, the two distinct positive integers 1 and (|n| + 1)^2 - n have infinitely many common neighbours in G_n, and in particular infinitely many common neighbours larger than both. Thus the conclusion of Theorem 1 fails for every n if three labels a < b < c are replaced by two labels.

## Conventions to note

* "Diophantine graph contains $K_{16,16}$" is read with the paper's
  definition: a graph isomorphic to some $D(V)$, each of which is a subgraph of
  $G_1$. The vertices of a $K_{s,t}$ subgraph are $s+t$ distinct integers.
* In (ii) the sets $A$ and $B$ may overlap; for $a=b\in A\cap B$ the condition
  says $a^2+n$ is a square.
* $\mathcal N_n(a,b,c)$ may contain $a$, $b$ or $c$ themselves and numbers
  below $c$; Theorem 1 counts only elements above the stated thresholds.
