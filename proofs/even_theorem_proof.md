# Doubly saturated $R(3,t)$-good graphs for even $t$: a proof

**Theorem E.** For every even $t \ge 20$, the circulant graph on $n = 5t-10$ vertices with
distance set
$$D \;=\; \{Q\} \,\cup\, \{2Q-4,\, 2Q-2,\, 2Q-1\} \,\cup\, \{2Q+3\} \,\cup\, [2Q+5,\ 5Q/2],
\qquad Q := t-2,$$
is a doubly saturated $R(3,t)$-good graph.

This is the exact even-$t$ analog of Conjecture 2 of arXiv:2604.21187 (proved for odd
$t \ge 17$): the distance set is the same "normal form" $D_2$ formula as in the odd case, with
the interval extended to $\lfloor 5Q/2 \rfloor = 5Q/2 = n/2$; since $n$ is even, the distance
$n/2$ contributes exactly one neighbour per vertex, so the graph is $(Q+1)$-regular, i.e.
$(t-1)$-regular, just as in the odd case. Together with the odd case, this proves the $s = 3$
case of Conjecture 1 of arXiv:2604.21187 for all $t \ge 17$: **for every $t \ge 17$ (of either
parity) except $t = 18$, there is a doubly saturated $R(3,t)$-good graph on $5t-10$
vertices.** (For $t = 18$ the formula graph at $Q=16$ fails and exhaustive search shows no
circulant works on $5t-10 = 80$ vertices — but doubly saturated $R(3,18)$-good circulants do
exist on $n \in \{87, 88, 89, 92, 94\}$ vertices and no other order (exhaustive for
$n \le 108$); e.g. $\mathrm{Circ}(87, \{1,4,9,11,21,23,31,37\})$, which is $(t-2)$-regular.
For $t = 16$, the formula graph at $Q = 14$ is not doubly saturated, but a sporadic
doubly saturated $R(3,16)$-good circulant on $70$ vertices exists, namely
$\mathrm{Circ}(70, \{5,15,16,24,25,28,34,35\})$; see the companion results file.)

Throughout, $Q \ge 18$ is even, $n = 5Q$, and $t = Q + 2$. For $x \in \mathbb{Z}_n$ write
$\|x\| = \min(x \bmod n, n - (x \bmod n))$. Let $G := \mathrm{Circ}(n, D)$, i.e. $x \sim y$ iff
$\|x - y\| \in D$.

We must prove:

* **(P1)** $G$ is triangle-free;
* **(P2)** $\alpha(G) \le t - 1 = Q + 1$;
* **(P3)** adding any non-edge creates a triangle;
* **(P4)** removing any edge creates an independent set of size $t = Q + 2$.

(Also $G$ is neither complete nor empty: $\|Q\| \in D$, $\|1\| \notin D$.)

## 0. The residue set

Let $A := \{\alpha \in \mathbb{Z}_n \setminus \{0\} : \|\alpha\| \in D\}$. Writing
$$M := \{2Q-4,\, 2Q-2,\, 2Q-1,\, 2Q+3\} \cup [2Q+5,\ 5Q/2], \qquad M' := 5Q - M,$$
we have $A = \{Q,\, 4Q\} \cup M \cup M'$ and explicitly
$$M' = [5Q/2,\ 3Q-5] \cup \{3Q-3,\, 3Q+1,\, 3Q+2,\, 3Q+4\},$$
$$M \cup M' = \{2Q-4, 2Q-2, 2Q-1, 2Q+3\} \cup [2Q+5,\ 3Q-5] \cup \{3Q-3, 3Q+1, 3Q+2, 3Q+4\}.$$
(The element $5Q/2$ is its own negative and lies in both $M$ and $M'$; this is the only place
the parity of $Q$ enters the description of $A$. Note that $M \cup M'$ is given by *exactly the
same formula* as in the odd case, where the two intervals $[2Q+5, (5Q-1)/2]$ and
$[(5Q+1)/2, 3Q-5]$ also concatenate to $[2Q+5, 3Q-5]$.)

Key exclusions, used repeatedly below (valid for $Q \ge 14$): the following are **not** in $A$:
$0$, $2Q$, $3Q$, $2Q+4$, $3Q-4$, all of $[1, Q-1] \cup [Q+1, 2Q-5]$, and
$\{2Q-3, 2Q+1, 2Q+2\}$, together with the negatives of all of these. Also
$A \subseteq \{Q, 4Q\} \cup [2Q-4,\ 3Q+4]$, and $A$ contains no element of norm $< Q$.

## 1. (P1): $G$ is triangle-free

A triangle through $0$ yields $\alpha, \beta \in A$ with $\alpha + \beta \in A$. We show
$(A + A) \cap A = \emptyset$. Cases (all sums mod $n$, $Q \ge 14$):

1. $\alpha = \beta = Q$: sum $2Q \notin A$.
2. $\{\alpha, \beta\} = \{Q, 4Q\}$: sum $0 \notin A$.
3. $\alpha = \beta = 4Q$: sum $8Q \equiv 3Q \notin A$.
4. $\alpha = Q$, $\beta \in M \cup M'$: sum $\in [3Q-4,\ 4Q+4]$, and
   $A \cap [3Q-4, 4Q+4] = \{3Q-3, 3Q+1, 3Q+2, 3Q+4, 4Q\}$, so we would need
   $\beta \in \{2Q-3, 2Q+1, 2Q+2, 2Q+4, 3Q\}$ — none of which lies in $M \cup M'$.
5. $\alpha = 4Q$, $\beta \in M \cup M'$: sum $\equiv \beta - Q \in [Q-4,\ 2Q+4]$, and
   $A \cap [Q-4, 2Q+4] = \{Q, 2Q-4, 2Q-2, 2Q-1, 2Q+3\}$, so we would need
   $\beta \in \{2Q, 3Q-4, 3Q-2, 3Q-1, 3Q+3\}$ — none lies in $M \cup M'$.
6. $\alpha, \beta \in M$: sum $\in [4Q-8,\ 5Q]$. Now $A \cap [4Q-8, 5Q] = \{4Q\}$
   (as $\max(M') = 3Q+4 < 4Q-8$ for $Q > 12$, and $5Q \equiv 0 \notin A$). Write
   $M = S \cup I$, $S = \{2Q-4, 2Q-2, 2Q-1, 2Q+3\}$, $I = [2Q+5,\ 5Q/2]$. Sums within $S$
   take the values $4Q + \{-8,-6,-5,-4,-3,-2,-1,+1,+2,+6\} \not\ni 4Q$. Sums $S + I$ hit $4Q$
   only if $I \ni 4Q - s$ for some $s \in S$, i.e. $I \ni 2Q+4, 2Q+2, 2Q+1$ or $2Q-3$ — all
   excluded since $\min I = 2Q + 5$. Sums $I + I$ lie in $[4Q+10,\ 5Q]$, which misses $4Q$ and
   meets $A$ nowhere ($5Q \equiv 0$). So no sum lands in $A$.
7. $\alpha, \beta \in M'$: symmetric to case 6 via $A = -A$.
8. $\alpha \in M$, $\beta \in M'$: write $\beta = 5Q - m$ with $m \in M$; the sum is
   $\alpha - m$ with $|\alpha - m| \le 5Q/2 - (2Q-4) = Q/2 + 4 < Q$ (as $Q > 8$), and $A$
   contains no residue of norm $< Q$ (the sum may be $0$, which is also fine). $\square$

## 2. (P2): $\alpha(G) \le Q+1$

This part of the odd-$t$ proof is **entirely parity-free** and transfers verbatim. We recall
the skeleton and note where (nothing) changes; full details are as in Sections 2.1–2.4 of the
odd-case proof (`conjecture2_proof.md` of the Conjecture 2 repository), whose Line Lemma we
reuse unchanged.

### 2.1 Pentagon decomposition

Write each vertex uniquely as $x + iQ$ with $x \in [0, Q-1]$, $i \in \mathbb{Z}_5$; call
$C_x = \{x + iQ : i \in \mathbb{Z}_5\}$ the chain with label $x$. Within a chain, indices
$i, j$ are adjacent iff $i - j \equiv \pm 1 \pmod 5$ (distance $Q \in D$; $\|2Q\| = 2Q \notin A$),
so each chain induces a pentagon. Between chains with labels $a < b$, $\delta := b - a$, a
vertex at index $i$ over $a$ and one at index $j$ over $b$ are adjacent iff
$j - i \equiv f(\delta) \pmod 5$, where
$$f(\delta) = \begin{cases} 3, & \delta \in \{1, 2, 4\},\\
2, & \delta \in \{3\} \cup [5,\ Q-5] \cup \{Q-3\},\\
1, & \delta \in \{Q-4,\ Q-2,\ Q-1\}. \end{cases}$$
*Verification (identical to the odd case; the computation never uses the parity of $Q$):*
the difference is $\delta + cQ$, $c = j - i \in \mathbb{Z}_5$, and
* $c = 0$: $\delta \in [1, Q-1]$, never in $A$;
* $c = 1$: $Q + \delta \in [Q+1, 2Q-1]$, in $A$ iff $\delta \in \{Q-4, Q-2, Q-1\}$;
* $c = 2$: $2Q + \delta$, in $A$ iff $2Q+\delta \in \{2Q+3\} \cup [2Q+5, 3Q-5] \cup \{3Q-3\}$,
  i.e. $\delta \in \{3\} \cup [5, Q-5] \cup \{Q-3\}$;
* $c = 3$: $3Q + \delta$, in $A$ iff $3Q + \delta \in \{3Q+1, 3Q+2, 3Q+4\}$, i.e.
  $\delta \in \{1, 2, 4\}$;
* $c = 4$: $4Q + \delta \equiv -(Q - \delta)$, norm $Q - \delta \in [1, Q-1]$, never in $A$.

Since $[1, Q-1]$ is the disjoint union of the three $f$-classes, each ordered pair of chains
carries exactly one forbidden offset, and an independent set is exactly a point set in
$[0, Q-1] \times \mathbb{Z}_5$ satisfying (C1) (at most two points per label, index-difference
$\pm 2$) and (C2) (no pair over labels $a < b$ at offset $f(b - a)$).

### 2.2 Twisted unrolling

The identity $f(\delta) + f(Q - \delta) \equiv -1 \pmod 5$ for all $\delta \in [1, Q-1]$ holds
exactly as in the odd case: $f(1) + f(Q-1) = 3 + 1$, $f(2) + f(Q-2) = 3+1$,
$f(3) + f(Q-3) = 2 + 2$, $f(4) + f(Q-4) = 3+1$, and $f(\delta) + f(Q-\delta) = 2+2$ for
$\delta \in [5, Q-5]$. Unrolling a point set by re-registering $(x, v)$ at $(x + kQ, v - k)$
for all $k \in \mathbb{Z}$ therefore produces a configuration on $\mathbb{Z} \times \mathbb{Z}_5$
in which any two points at label-distance $\in [1, Q-1]$ obey the uniform rule
$v' - v \not\equiv f(\text{label-distance})$.

### 2.3 The Line Lemma

The line model (same label: two points at index difference $\pm 2$; label distance $1, 2, 4$:
offset $\ne 3$; label distance $3$: offset $\ne 2$; label distance $\ge 5$: offset $\ne 2$)
makes **no reference to $Q$**. We reuse the Line Lemma of the odd-case proof verbatim:

**Line Lemma.** *Every line-model configuration occupying a window of $w \ge 7$ consecutive
labels has at most $w + 1$ points.*

Its proof is the finite automaton certificate (17,167 states, potential $U \le 1$, locally
checkable transition inequality, base cases $w = 7$), already machine-verified and formalized
in Lean (`RequestProject/LineAuto.lean` of the Conjecture 2 formalization). Any window of
$w \le Q - 4$ consecutive unrolled labels of our point set is a valid line-model configuration,
because all label distances are $\le Q - 5$, where $f \equiv 3$ on $\{1,2,4\}$ and $f \equiv 2$
on $\{3\} \cup [5, Q-5]$.

### 2.4 Averaging over seams

Suppose an independent set has $N = Q + 2$ points over the $Q$ cyclic labels. For
$r \in \mathbb{Z}_Q$ let seam $S_r$ collect the points over the 5 cyclic labels
$\{r-2, \dots, r+2\}$; then $\sum_r |S_r| = 5N = 5Q + 10 < 6Q$ (as $Q > 10$), so some seam has
$|S_r| \le 5$. The complementary $Q - 5$ labels are consecutive; by the Line Lemma with
$w = Q - 5 \ge 7$ (valid since $Q \ge 12$) they carry at most $Q - 4$ points. Total:
$N \le 5 + (Q - 4) = Q + 1$, a contradiction. $\square$

## 3. (P3): adding any non-edge creates a triangle

By vertex-transitivity, consider the non-edge $\{0, g\}$,
$g \in [1,\ 5Q/2] \setminus D$, i.e.
$g \in [1, Q-1] \cup [Q+1, 2Q-5] \cup \{2Q-3, 2Q, 2Q+1, 2Q+2, 2Q+4\}$. We exhibit $c$ with
$\|c\| \in D$ and $\|c - g\| \in D$; then $\{0, g, c\}$ is a triangle after adding $\{0,g\}$.
All checks are direct memberships using $Q \ge 18$ even.

**Low range $g \in [1, Q-1]$:**
* $g \in [1,\ Q/2 - 5]$: take $c = g + 5Q/2$. Then $c - g = 5Q/2 \in D$ and
  $\|c\| = 5Q/2 - g \in [2Q + 5,\ 5Q/2 - 1] \subseteq D$. Valid.
* $g \in [9,\ Q-1]$: take $c = g + (2Q-4)$. Then $c - g = 2Q - 4 \in D$ and
  $c \in [2Q+5,\ 3Q-5]$, so $\|c\| \in \{c,\ 5Q - c\} \subseteq [2Q+5,\ 3Q-5]$'s norm range,
  i.e. $\|c\| \in [2Q+5,\ 5Q/2] \subseteq D$. Valid.
* leftover $g \in \{5, 6, 7, 8\}$ with $g > Q/2 - 5$ (nonempty only for $Q \le 24$):
  $g = 5$: $c = 2Q+3$ ($c - g = 2Q - 2$); $g = 6$: $c = -(2Q-1)$ ($c - g = -(2Q+5)$);
  $g = 7$: $c = 2Q+3$ ($c - g = 2Q-4$); $g = 8$: $c = 2Q+7$ ($c - g = 2Q - 1$;
  $2Q + 7 \le 5Q/2$ for $Q \ge 14$). All valid.
  (For $Q \ge 18$, $[1, Q/2-5] \cup \{5,\dots,8\} \cup [9, Q-1] \supseteq [1, Q-1]$ since
  $Q/2 - 5 \ge 4$.)

**Mid range $g = Q + d$, $d \in [1, Q-5] \cup \{Q-3\}$, and specials
$g \in 2Q + \{0, 1, 2, 4\}$:**
* $d \notin \{1, 2, 4\}$ (including $d = Q-3$): take $c = g + Q = 2Q + d$. Then $c - g = Q \in D$
  and $\|2Q + d\| \in D$: for $d = 3$ it is $2Q + 3$; for $d \in [5,\ Q/2]$ it is
  $2Q + d \in [2Q+5,\ 5Q/2]$; for $d \in [Q/2 + 1,\ Q-5]$ it is $3Q - d \in [2Q+5,\ 5Q/2 - 1]$;
  for $d = Q - 3$ it is $2Q + 3$.
* $d = 1$: $c = g + (2Q-4) = 3Q - 3$, $\|c\| = 2Q + 3 \in D$. Valid.
* $d = 2$: $c = g + (2Q-1) = 3Q + 1$, $\|c\| = 2Q - 1 \in D$. Valid.
* $d = 4$: $c = g + (2Q-2) = 3Q + 2$, $\|c\| = 2Q - 2 \in D$. Valid.
* $g = 2Q$: $c = Q$ ($\|c\| = Q$, $\|c - g\| = Q$). Valid.
* $g = 2Q+1$: $c = 3Q+1$ ($\|c\| = 2Q-1$, $c - g = Q$). Valid.
* $g = 2Q+2$: $c = 3Q+2$ ($\|c\| = 2Q-2$, $c - g = Q$). Valid.
* $g = 2Q+4$: $c = 3Q+4$ ($\|c\| = 2Q-4$, $c - g = Q$). Valid. $\square$

## 4. (P4): removing any edge creates an independent $t$-set

By vertex-transitivity it suffices to remove $e = \{0, d\}$, $d \in D$, and exhibit
$S \ni 0, d$ with $|S| = Q + 2$ whose only pair at an edge-distance is $\{0, d\}$. We use
chain coordinates $(x, i) \mapsto x + iQ$ and the offset rules of §2.1. The three templates
of the odd-case proof work verbatim, with the range of template C extended to $k \le Q/2$; each
template has $Q + 2$ points, and a finite check against the $f$-table shows the unique
violating pair is the deleted edge.

**Template A ($d = Q$; the deleted edge is intra-chain, indices $0, 1$ of chain $0$):**
chain $0 \mapsto \{0, 1, 3\}$; chains $1, 2, 4 \mapsto \{0\}$; chain $3 \mapsto \{4\}$;
chains $x \in [5,\ Q-5] \mapsto \{4\}$; chain $Q-4 \mapsto \{3\}$; chain $Q-3 \mapsto \{4\}$;
chains $Q-2, Q-1 \mapsto \{3\}$. ($3 + 4 + (Q - 9) + 4 = Q + 2$ points.)

**Template B ($d = 2Q - e$, $e \in \{1, 2, 4\}$; the deleted edge is $(0,0)$–$(Q-e, 1)$,
offset $f(Q - e) = 1$):** chain $0 \mapsto \{0, 2\}$; chain $Q-e \mapsto \{4, 1\}$;
chains $1, 2, 4 \mapsto \{1\}$ (and chain $3 \mapsto \{1\}$ as well when $e = 1$); every other
chain $\mapsto \{0\}$.

**Template C ($d = 2Q + k$, $k \in \{3\} \cup [5,\ Q/2]$; the deleted edge is $(0,0)$–$(k, 2)$,
offset $f(k) = 2$):** chains $0$ and $k \mapsto \{0, 2\}$; chains
$x \in (0, k) \cup (k,\ Q-5] \mapsto \{1\}$; chains $x \in [Q-4,\ Q-1] \mapsto \{0\}$.
This template requires $k + 4 < Q - 4$, i.e. $k \le Q - 9$; since $k \le Q/2$, this holds for
all $Q \ge 18$. (This is precisely where $Q \ge 18$ is needed: for $Q = 16$ the extreme case
$k = Q/2 = 8 > Q - 9 = 7$ fails, and indeed no doubly saturated $R(3,18)$-good circulant
exists.) Note $k = Q/2$ handles the halving distance $d = 5Q/2 = n/2$; the deleted edge
$\{0, n/2\}$ is a single edge, and the unique violating pair of the template is exactly it.

These cover all of $D$: $d = Q$ (A); $d \in \{2Q-4, 2Q-2, 2Q-1\}$ (B with $e = 4, 2, 1$);
$d = 2Q + k$ with $k \in \{3\} \cup [5, Q/2]$ hits $\{2Q+3\} \cup [2Q+5,\ 5Q/2]$ (C). $\square$

## 5. Assembly

$G$ is triangle-free (P1) with $\alpha(G) \le Q + 1 = t - 1$ (P2), so $G$ is $R(3,t)$-good.
Every added edge creates a triangle (P3) and every deleted edge creates an independent set of
size $t$ (P4). $G$ is neither complete nor empty. Hence $G$ is a doubly saturated
$R(3,t)$-good graph on $5t - 10$ vertices, for every even $t \ge 20$. $\blacksquare$

## Appendix: machine verification

The script `even_verify.py` (in `verification/`; companion to this proof) checks, for every even
$Q \in [18, 100]$: the $f$-table of §2.1 against the literal adjacency of
$\mathrm{Circ}(5Q, D)$; sum-freeness of $A$ (P1); every maximality witness of §3; and every
deletion template of §4, including that the unique violating pair is the deleted edge and the
$D$-coverage of the case split. Independently, a bitset exact checker (`checker.c`) has
confirmed end-to-end that $\mathrm{Circ}(5Q, D)$ is doubly saturated $R(3, Q+2)$-good for all
even $Q \in [18, 152]$. The Line Lemma certificate is reused unchanged from the odd-case
proof, where it is machine-checked (`line_lemma_cert.py`) and formalized in Lean
(`LineAuto.lean`).
