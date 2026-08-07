# A Proof of Conjecture 2 of Przybocki–Mackey–Heule–Subercaseaux

**Statement (Conjecture 2 of [arXiv:2604.21187]).** For every odd $t \ge 17$, the circulant
graph on $5t-10$ vertices with distance set
$$D \;=\; [t-4,\,t-3] \,\cup\, [t+1,\,(3t-9)/2] \,\cup\, \{(3t-5)/2\} \,\cup\, \{2t-4\}$$
is doubly saturated $R(3,t)$-good.

Throughout, set $q := t-2$ (so $q$ is odd, $q \ge 15$) and $n := 5q = 5t-10$. For
$x \in \mathbb{Z}/n\mathbb{Z}$ write $\|x\| := \min(x \bmod n,\, n - (x \bmod n))$. In terms of $q$,
$$D \;=\; \{q-2,\,q-1\} \,\cup\, [q+3,\,(3q-3)/2] \,\cup\, \{(3q+1)/2\} \,\cup\, \{2q\}.$$
We must prove four things about $G := \mathrm{Circ}(n, D)$:

* **(P1)** $G$ is triangle-free;
* **(P2)** $\alpha(G) \le t-1 = q+1$;
* **(P3)** adding any non-edge to $G$ creates a triangle;
* **(P4)** removing any edge from $G$ creates an independent set of size $t = q+2$.

(Also $G$ is neither complete nor empty: $\|1\| \notin D$ and $\|q\| \cdot 2 \dots$ — distance
$2q \in D$ is an edge and distance $1 \notin D$ is a non-edge.)

---

## 0. The multiplier-2 normal form

**Lemma 0.** Let
$$D_2 \;:=\; \{q\} \,\cup\, \{2q-4,\,2q-2,\,2q-1\} \,\cup\, \{2q+3\} \,\cup\, [2q+5,\,(5q-1)/2].$$
Then for every $x \in \mathbb{Z}/n\mathbb{Z}$: $\|x\| \in D \iff \|2x\| \in D_2$. Consequently
$x \mapsto 2x$ is a graph isomorphism $\mathrm{Circ}(n,D) \to \mathrm{Circ}(n,D_2) =: G_2$.

*Proof.* Since $\gcd(2,n)=1$, doubling permutes $\mathbb{Z}/n\mathbb{Z}$; it suffices to check
$\{\|2d\| : d \in D\} = D_2$ and that the counts agree ($|D| = |D_2| = (q+1)/2$).
Compute, using $q$ odd:
$\|2(q-2)\| = 2q-4$; $\|2(q-1)\| = 2q-2$; $\|2 \cdot \tfrac{3q+1}{2}\| = \|3q+1\| = 2q-1$;
$\|2\cdot 2q\| = \|4q\| = q$. For the interval, $2\,[q+3,\,(3q-3)/2]$ = the even numbers of
$[2q+6,\,3q-3]$; those $\le (5q-1)/2$ stay put (the even numbers of $[2q+6,(5q-1)/2]$), and those
$\ge (5q+1)/2$ reflect to $5q - (\text{even}) =$ the odd numbers of $[2q+3,\,(5q-1)/2]$. The union
of "evens $\ge 2q+6$" and "odds $\ge 2q+3$" inside $[2q+3, (5q-1)/2]$ is exactly
$\{2q+3\} \cup [2q+5, (5q-1)/2]$. $\square$

From now on we work exclusively with $G_2$. All four properties (P1)–(P4) are isomorphism-invariant,
and explicit witnesses transfer through $x \mapsto 2^{-1}x$ where $2^{-1} = (5q+1)/2$.

Write $A := \{\,\alpha \in \mathbb{Z}_n \setminus \{0\} : \|\alpha\| \in D_2\,\}$
(the "edge residues"). Explicitly $A = \{q, 4q\} \cup M \cup M'$, where
$$M = \{2q-4,\,2q-2,\,2q-1,\,2q+3\} \cup [2q+5,\,(5q-1)/2], \qquad M' = 5q - M,$$
$$M' = [(5q+1)/2,\,3q-5] \cup \{3q-3,\,3q+1,\,3q+2,\,3q+4\}.$$
Note $M \cup M' \subseteq [2q-4,\,3q+4]$ and (for $q \ge 15$) the following values are **not**
in $A$: $0, 2q, 3q, 2q+4, 3q-4$, everything in $[1,q-1] \cup [q+1, 2q-5]$, and
$\{2q-3, 2q+1, 2q+2\}$ together with their negatives.

## 1. (P1): $G_2$ is triangle-free

A triangle through $0$ is a pair $u, v$ with $u, v, v-u \in A$; equivalently
$\alpha, \beta \in A$ with $\alpha + \beta \in A$. We show $(A + A) \cap A = \emptyset$.
Take $\alpha, \beta \in A$ and go through the cases (all sums are read in $\mathbb{Z}_n$, using
$q \ge 15$):

1. $\alpha = \beta = q$: sum $2q \notin A$.
2. $\{\alpha,\beta\} = \{q, 4q\}$: sum $0 \notin A$.
3. $\alpha = \beta = 4q$: sum $8q \equiv 3q \notin A$.
4. $\alpha = q$, $\beta \in M \cup M'$: sum $\in [3q-4,\,4q+4]$, and
   $A \cap [3q-4, 4q+4] = \{3q-3, 3q+1, 3q+2, 3q+4, 4q\}$, so we would need
   $\beta \in \{2q-3,\,2q+1,\,2q+2,\,2q+4,\,3q\}$ — but none of these lies in $M \cup M'$.
5. $\alpha = 4q$, $\beta \in M \cup M'$: sum $\equiv \beta - q \in [q-4,\,2q+4]$, and
   $A \cap [q-4, 2q+4] = \{q,\,2q-4,\,2q-2,\,2q-1,\,2q+3\}$, so we would need
   $\beta \in \{2q,\,3q-4,\,3q-2,\,3q-1,\,3q+3\}$ — none lies in $M \cup M'$
   (note $3q-4 > 3q-5$ and $3q+3 \notin \{3q-3,3q+1,3q+2,3q+4\}$).
6. $\alpha, \beta \in M$: sum $\in [4q-8,\,5q-1]$ and $A \cap [4q-8, 5q-1] = \{4q\}$
   (since $\max M' = 3q+4 < 4q-8$ for $q > 12$). Write $M = S \cup I$ with
   $S = \{2q-4, 2q-2, 2q-1, 2q+3\}$, $I = [2q+5, (5q-1)/2]$. Sums $S+S$ take the values
   $4q + \{-8,-6,-5,-4,-3,-2,-1,+1,+2,+6\} \not\ni 4q$. Sums $S + I$ hit $4q$ only if
   $I \ni 4q - s$ for $s \in S$, i.e. $I \ni 2q+4, 2q+2, 2q+1, 2q-3$ — all excluded.
   Sums $I + I \ge 4q+10 > 4q$ and $\le 5q-1 < 5q$. So $4q$ is never attained.
7. $\alpha, \beta \in M'$: then $-\alpha, -\beta \in M$ and
   $\alpha + \beta \in A \iff -(\alpha+\beta) \in A$ (as $A = -A$), contradicting case 6.
8. $\alpha \in M$, $\beta \in M'$: write $\beta = 5q - m$, $m \in M$; the sum is
   $\alpha - m$ with $|\alpha - m| \le (5q-1)/2 - (2q-4) = (q+7)/2 < q$, and $A$ contains
   no residue of norm $< q$. So the sum is not in $A$ (it may be $0$, also fine). $\square$

## 2. (P2): $\alpha(G_2) \le q+1$

This is the heart of the proof. It proceeds by a *pentagon decomposition*, a *twisted unrolling*,
a *line lemma* proved by a finite automaton certificate, and a final *averaging* step.

### 2.1 Pentagon decomposition

Split the vertex set as $\mathbb{Z}_n = \{\, x + iq \;:\; x \in [0, q-1],\; i \in \mathbb{Z}_5 \,\}$.
Call $C_x := \{x, x+q, x+2q, x+3q, x+4q\}$ the **chain** with label $x$, and call $i$ the
**pentagon index**. Every vertex has unique coordinates $(x, i)$.

**Within a chain:** indices $i, j$ give distance $\|(i-j)q\|$, which is $q \in D_2$ for
$i - j \equiv \pm 1$ and $2q \notin D_2$ for $i - j \equiv \pm 2$. So each chain induces a
5-cycle $C_5$ (in pentagon-index adjacency $i \sim i \pm 1$), and an independent set meets each
chain in a $C_5$-independent set: $\emptyset$, a singleton, or a pair $\{i, i+2\}$.

**Between chains:** let $0 \le a < b \le q-1$, $\delta := b - a \in [1, q-1]$, and let the two
vertices be $(a, i)$ and $(b, j)$, with $c := j - i \bmod 5$. Their difference is
$\delta + cq$, and one checks from the definition of $D_2$ (using $q \ge 11$, $q$ odd):

* $c = 0$: $\|\delta\| = \delta \in [1, q-1]$, never in $D_2$.
* $c = 1$: $\|\delta + q\| = q + \delta \in [q+1, 2q-1]$; in $D_2$ iff
  $\delta \in \{q-4,\,q-2,\,q-1\}$.
* $c = 2$: $\|\delta + 2q\| = \min(2q+\delta,\,3q-\delta)$; in $D_2$ iff
  $\delta \in \{3\} \cup [5,\,q-5] \cup \{q-3\}$.
* $c = 3$: $\|\delta + 3q\| = 2q - \delta \in [q+1, 2q-1]$; in $D_2$ iff
  $\delta \in \{1, 2, 4\}$.
* $c = 4$: $\|\delta + 4q\| = q - \delta \in [1, q-1]$, never in $D_2$.

Since $[1,q-1] = \{1,2,4\} \sqcup (\{3\} \cup [5,q-5] \cup \{q-3\}) \sqcup \{q-4,q-2,q-1\}$,
**each ordered pair of chains carries exactly one forbidden index-offset**
$$f(\delta) = \begin{cases} 3, & \delta \in \{1,2,4\},\\ 2, & \delta \in \{3\} \cup [5, q-5] \cup \{q-3\},\\ 1, & \delta \in \{q-4,\,q-2,\,q-1\}. \end{cases}$$
That is: vertices $(a,i)$ and $(b,j)$ with $a<b$ are adjacent iff ($a = b$ and $j - i = \pm1$) or
($a \ne b$ and $j - i \equiv f(b-a) \pmod 5$). The rule is *elementwise*: an independent set is
the same thing as a finite set of **points** $(x, v) \in [0,q-1] \times \mathbb{Z}_5$ such that

* (C1) points sharing a label have index-difference $\pm 2$ (so $\le 2$ points per label), and
* (C2) for labels $a < b$: no point over $a$ with index $i$ and point over $b$ with index
  $i + f(b-a)$.

We must show: **at most $q+1$ points.** Suppose for contradiction some independent set has
exactly $q + 2$ points (pass to a subset if larger).

### 2.2 Twisted unrolling

The key identity: for all $\delta \in [1, q-1]$,
$$f(\delta) + f(q - \delta) \equiv -1 \pmod 5 .$$
(Check: $f(1)+f(q-1) = 3+1$; $f(2)+f(q-2) = 3+1$; $f(3)+f(q-3)=2+2$; $f(4)+f(q-4) = 3+1$;
$f(\delta)+f(q-\delta) = 2+2$ for $\delta \in [5, q-5]$.)

Extend labels to all of $\mathbb{Z}$: a point $(x, v)$ is re-registered at label $x + q$ with
index $v - 1$; formally, for a point set $P$ define $\widehat P = \{(x + kq,\, v - k) : (x,v) \in P,\, k \in \mathbb{Z}\}$.
Using the identity above one verifies: **for any two unrolled points at labels $y > x$ with
$y - x \in [1, q-1]$, the constraint is uniformly** $v_y - v_x \not\equiv f(y - x)$, regardless of
which period representatives are involved. (For a pair inside one period this is (C2); for a pair
straddling a period boundary, apply (C2) to the underlying chains with $\delta' = q - (y-x)$ and
translate via $f(q - \delta) = -1 - f(\delta)$ and the index shift $-1$.)

### 2.3 The line model and the Line Lemma

Consider the following **line model**, with no reference to $q$: finitely many points
$(x, v) \in \mathbb{Z} \times \mathbb{Z}_5$ such that

* same label: at most two points, with index difference $\pm 2$;
* label distance $1, 2$ or $4$: $v' - v \ne 3$ (later minus earlier);
* label distance $3$: $v' - v \ne 2$;
* label distance $\ge 5$: $v' - v \ne 2$.

By §2.1–2.2, any $w \le q - 4$ **consecutive** (unrolled) labels of our point set form a valid
line-model configuration of width $w$: all label distances are $\le q-5$, where $f \equiv 3$ on
$\{1,2,4\}$ and $f \equiv 2$ on $\{3\} \cup [5, q-5]$.

**Line Lemma.** *Every line-model configuration occupying a window of $w \ge 7$ consecutive
labels has at most $w + 1$ points.*

*Proof (finite automaton certificate).* Process a window column by column. The information the
past imposes on the future is captured by the state
$$s = (c_1, c_2, c_3, c_4;\, F),$$
where $c_j \subseteq \mathbb{Z}_5$ is the point set of the column at distance $j$ back, and
$F \subseteq \mathbb{Z}_5$ is the monotone set $\{ v + 2 : v$ occurs in some column $\ge 5$ back$\}$
of *permanently forbidden* future values (this is exactly the content of the distance-$\ge 5$
rule). A new column $c$ is legal iff $c$ is $C_5$-independent, $c \cap (F \cup (c_4 + 2)) = \emptyset$,
and $c$ avoids $c_1 + 3$, $c_2 + 3$, $c_3 + 2$, $c_4 + 3$. Define
$$V_w(s) := \max\{\, (\#\text{points}) - w \;:\; \text{legal configurations of width } w \text{ ending in state } s \,\}.$$
A finite computation over this automaton (17{,}167 reachable states) shows:
$$\max_s V_w(s) \;=\; 4, 3, 2, 1 \text{ for } w = 4, 5, 6, 7, \text{ and } \max_s V_w(s) = 1 \text{ for all } 7 \le w \le 80.$$
Moreover the pointwise maximum $U(s) := \max_{7 \le w \le 80} V_w(s)$ satisfies the two locally
checkable certificate properties:
* every legal transition $s \xrightarrow{c} s'$ has $U(s) + |c| - 1 \le U(s')$, and
* $\max_s U(s) = 1$.

By induction on $w \ge 7$ ($V_7 \le U$ by construction; if $V_w \le U$ pointwise then
$V_{w+1}(s') = \max_{s \to s'} V_w(s) + |c| - 1 \le \max_{s\to s'} U(s) + |c| - 1 \le U(s')$),
we get $V_w \le U \le 1$ for **all** $w \ge 7$, i.e. at most $w+1$ points. $\square$

*(Intuition for why the bonus is $+1$: the distance-$\ge 5$ rule makes $F$ grow monotonically;
values recurring far apart must pairwise avoid the directed difference $2$, which confines a long
window to at most two adjacent "plateau" values $\{c, c+1\}$, and $\{c, c+1\}$ is not
$C_5$-independent, so the steady state is $\le 1$ point per column. Short bursts — up to four
consecutive doubleton columns with index shifts $0,2,4,1$ — are possible but are paid back with
interest by forced empty columns immediately afterwards.)*

### 2.4 Averaging over seams

Now finish (P2). Our putative independent set has $N = q + 2$ points over the $q$ cyclic labels.
For $r \in \mathbb{Z}_q$ let the **seam** $S_r$ be the 5 cyclic labels $\{r-2, \dots, r+2\}$ and
count points over them. Each point lies in exactly 5 seams, so
$\sum_r |S_r| = 5N = 5q + 10 < 6q$ (as $q > 10$). Hence some seam has $|S_{r}| \le 5$.
The complementary $q - 5$ labels $\{r+3, \dots, r+q-3\}$ are *consecutive*, so by §2.3 (with
$w = q-5 \ge 7$, valid since $q \ge 12$) they carry at most $q - 4$ points. Total:
$N \le 5 + (q-4) = q + 1 < q+2$, a contradiction. $\square$

Together with the trivial lower bound (any $q$ consecutive vertices of $G_2$, e.g. $[0, q-1]$,
are independent since $D_2 \cap [1, q-1] = \emptyset$; adding the two vertices … — in fact
(P4) below exhibits independent sets of size $q+1$), (P2) gives $\alpha(G_2) = q + 1 = t - 1$,
so $G_2$ has no independent set of size $t$: it is $R(3,t)$-good given (P1).

## 3. (P3): adding any non-edge creates a triangle

By vertex-transitivity it suffices to consider the non-edge $\{0, g\}$ with
$g \in [1, (5q-1)/2] \setminus D_2$, i.e.
$g \in [1, q-1] \cup [q+1, 2q-5] \cup \{2q-3,\,2q,\,2q+1,\,2q+2,\,2q+4\}$.
We exhibit a common neighbour $c$ of $0$ and $g$ (then $\{0, g, c\}$ is a triangle after adding
the edge). "Valid" means $\|c\| \in D_2$ and $\|c - g\| \in D_2$. All verifications are direct
membership checks in $D_2$; recall $q \ge 15$ odd.

**Low range $g \in [1, q-1]$:**
* $g \in [1, (q-9)/2]$: take $c = g + \tfrac{5q-1}{2}$. Then $c - g = \tfrac{5q-1}{2} \in D_2$ and
  $\|c\| = \tfrac{5q+1}{2} - g \in [2q+5,\, \tfrac{5q-1}{2}]$ (and $\ne 2q+4$ since
  $g \ne \tfrac{q-7}{2}$ here). Valid.
* $g = \tfrac{q-7}{2}$: take $c = g + (2q+3) = \tfrac{5q-1}{2}$. Both $\|c\|$ and $c-g = 2q+3$
  lie in $D_2$.
* $g \in [9, q-1]$: take $c = g + (2q - 4)$; then $c - g = 2q-4 \in D_2$, and
  $c \in [2q+5,\,3q-5]$, whose norm is $c$ itself (if $c \le \tfrac{5q-1}{2}$) or $5q - c \in
  [2q+5, \tfrac{5q-1}{2}]$ — in $D_2$ either way. Valid.
* leftover $g \in \{5, 6, 7, 8\} \cap [\tfrac{q-5}{2},\, 8]$ (nonempty only for $q \le 21$):
  $g=5$: $c = 2q+3$ ($c - g = 2q-2$); $g=6$: $c = -(2q-1)$ ($c - g = -(2q+5)$);
  $g=7$: $c = 2q+3$ ($c-g = 2q-4$); $g=8$: $c = 2q+7$ ($c - g = 2q-1$; $2q+7 \le \tfrac{5q-1}{2}$
  for $q \ge 15$). All valid.

**Mid range $g = q + d$, $d \in [1, q-5] \cup \{q-3\}$, and specials $g \in 2q + \{0,1,2,4\}$:**
* $d \notin \{1, 2, 4\}$ (including $d = q-3$): take $c = q + g = 2q + d$. Then $c - g = q \in D_2$
  and $\|2q+d\| \in D_2$: for $d = 3$ it is $2q+3$; for $d \in [5, \tfrac{q-1}{2}]$ it is
  $2q + d \in [2q+5, \tfrac{5q-1}{2}]$; for $d \in [\tfrac{q+1}{2}, q-5]$ it is
  $3q - d \in [2q+5, \tfrac{5q-1}{2}]$; for $d = q-3$ it is $2q+3$.
* $d = 1$: $c = g + (2q-4) = 3q - 3$, $\|c\| = 2q+3$. Valid.
* $d = 2$: $c = g + (2q-1) = 3q + 1$, $\|c\| = 2q-1$. Valid.
* $d = 4$: $c = g + (2q-2) = 3q + 2$, $\|c\| = 2q-2$. Valid.
* $g = 2q$: $c = q$ ($\|c\| = q$, $\|c - g\| = q$). Valid.
* $g = 2q+1$: $c = 3q+1$ ($\|c\| = 2q-1$, $c - g = q$). Valid.
* $g = 2q+2$: $c = 3q+2$ ($\|c\| = 2q-2$, $c - g = q$). Valid.
* $g = 2q+4$: $c = 3q+4$ ($\|c\| = 2q-4$, $c - g = q$). Valid. $\square$

## 4. (P4): removing any edge creates an independent $t$-set

By vertex-transitivity it suffices to remove the edge $e = \{0, d_2\}$, $d_2 \in D_2$, and exhibit
a set $S \ni 0, d_2$ of size $q + 2$ that is independent in $G_2 - e$; i.e. **exactly one** pair
of $S$ at an edge-distance, namely $\{0, d_2\}$. We describe $S$ in chain coordinates
$(x, i) \mapsto x + iq$; "chain $x \mapsto \{i, j\}$" places points $(x,i), (x,j)$. Recall the
rules of §2.1; a routine check of each template against them (finitely many cases, by the ranges
of §2.1's table) shows exactly one violating pair. Each template has $q + 2$ points.

**Template A ($d_2 = q$; the deleted edge is intra-chain, indices $0,1$ of chain 0):**
chain $0 \mapsto \{0, 1, 3\}$ (three points; its only $C_5$-violation is the pair $(0,1)$, i.e.
the vertices $0$ and $q$); chains $1, 2, 4 \mapsto \{0\}$; chain $3 \mapsto \{4\}$;
chains $x \in [5, q-5] \mapsto \{4\}$; chain $q-4 \mapsto \{3\}$; chain $q-3 \mapsto \{4\}$;
chains $q-2, q-1 \mapsto \{3\}$.

**Template B ($d_2 = 2q - e$, $e \in \{1, 2, 4\}$; edge = $(0,0)$–$(q-e, 1)$, offset
$f(q-e) = 1$):** chain $0 \mapsto \{0, 2\}$; chain $q - e \mapsto \{4, 1\}$ (offset pattern
$4 = f + \ldots$: the only cross pair at offset $1$ is $(0) \to (1)$, exactly the deleted edge);
chains $1, 2, 4$ (and also $3$ if $e = 1$) $\mapsto \{1\}$; every other chain $\mapsto \{0\}$.

**Template C ($d_2 = 2q + k$, $k \in \{3\} \cup [5, \tfrac{q-1}{2}]$; edge = $(0,0)$–$(k, 2)$,
offset $f(k) = 2$):** chains $0$ and $k \mapsto \{0, 2\}$ (equal doubletons at generic distance:
the unique cross pair at offset 2 is $(0) \to (2)$, the deleted edge); chains
$x \in (0, k) \cup (k, q-5] \mapsto \{1\}$; chains $x \in [q-4, q-1] \mapsto \{0\}$.
*(This template needs $k + 4 < q - 4$, i.e. $k \le q - 9$, which holds for $q \ge 17$; the single
exceptional case $(q, k) = (15, 7)$ is covered by the explicit set below.)*

**Exceptional certificate for $q = 15$, $d_2 = 37$:** chains $0 \mapsto \{0,3\}$,
$7 \mapsto \{2,4\}$, $14 \mapsto \{2\}$, $\{3,5,6,10,11,12,13\} \mapsto \{3\}$,
$\{1,2,4,8,9\} \mapsto \{4\}$.

These cover all of $D_2 = \{q\} \cup \{2q-4, 2q-2, 2q-1\} \cup \{2q+3\} \cup [2q+5, (5q-1)/2]$
(note $2q + k$ with $k$ ranging over $\{3\} \cup [5, (q-1)/2]$ hits $\{2q+3\} \cup
[2q+5, (5q-1)/2]$ exactly). $\square$

## 5. Assembly

$G_2$ (hence $G$) is triangle-free (P1) with $\alpha \le t-1$ (P2), so it is $R(3,t)$-good; it is
maximal (P3) and deletion-critical (P4); and it is neither complete nor empty. Hence $G$ is a
doubly saturated $R(3,t)$-good graph on $5t - 10$ vertices for every odd $t \ge 17$, proving
Conjecture 2. $\blacksquare$

---

## Appendix: what was machine-verified

All finite computations referenced above were performed and cross-checked by scripts in this
repository (in `verification/`):

* `chain_model.py` — verifies the pentagon-decomposition rule table $f$ against the literal
  adjacency of $\mathrm{Circ}(5q, D_2)$ for several $q$ (all $\delta \in [1,q-1]$, all offsets).
* `line_lemma_cert.py` — builds the line-model automaton, computes $V_w$, and verifies the
  certificate conditions (17,167 states; $\max U = 1$; transition inequality; base $w = 7$).
* `verify_all.py` / `run_verify.py` — for every odd $q \in [15, 101]$: the isomorphism of Lemma 0,
  triangle-freeness, the maximality witness table, and all deletion certificates (Templates A–C
  and the one exceptional case), checking in each case that the *only* violating pair is the
  deleted edge.
* `conj2_check.py` — independent end-to-end SAT verification (PySAT/CaDiCaL) that the original
  construction is doubly saturated $R(3,t)$-good for $t = 17, 19, 21, 23$, matching the paper's
  own checker.

The only computational step that is an essential part of the *proof* (rather than a sanity check)
is the automaton certificate for the Line Lemma; it is a finite, deterministic computation
(a few seconds) of the same nature as a checked pigeonhole table, and is exactly the kind of
statement Lean's `decide`/`native_decide` can consume.
