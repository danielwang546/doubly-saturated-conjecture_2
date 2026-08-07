# Doubly saturated $R(5,t)$-good circulants for all even $t \ge 8$

**Theorem.** For every even $t \ge 8$, writing $q := t - 2$ and $n := 11q - 7 = 11t - 29$,
the circulant graph on $n$ vertices with distance set
$$D(q) \;=\; \{q\} \;\cup\; \{\,d \text{ even} : 2q-2 \le d \le 3q-4\,\} \;\cup\; [\,4q-3,\ \tfrac{11q-8}{2}\,]$$
is a doubly saturated $R(5,t)$-good graph. In particular $\mathsf{DS}(5,t) \le 11t - 29$
for all even $t \ge 8$.

Here $R(s,t)$-good means: no clique $K_s$, no independent set of size $t$; *doubly
saturated* means additionally that adding any edge creates a $K_5$ and removing any edge
creates an independent $t$-set. $\mathrm{Circ}(n, D)$ has vertex set $\mathbb{Z}_n$ with
$x \sim y$ iff the circular distance $\min(x-y \bmod n,\, y-x \bmod n)$ lies in $D$.

The graph is $(4q+2)$-regular ($|D| = 2q+1$): the top interval
$T = [4q-3, (11q-8)/2]$ has $3q/2$ elements and reaches $\lfloor n/2 \rfloor$
("top-anchored"), the short even block $E$ has $q/2$ elements, plus the singleton $q$.
At $q = 6$ and $q = 8$ the formula reproduces exactly (same multiplier class) the
extremal graphs $\mathrm{Circ}(59, \cdot)$ and $\mathrm{Circ}(81, \cdot)$ found by
exhaustive search, where $11t-29$ is the true circulant minimum. The structural shape —
singleton $+$ sporadic short block $+$ top-anchored interval — is the same as in the
proven $s = 3$ family $D_2(q)$ and the $s=4$ family $\{q\} \cup [2q+1, 3q]$ of
arXiv:2604.21187.

Status of the proof: $\omega \le 4$ and $\alpha = q+1$ are proved below for all even
$q \ge 6$; both saturation properties are proved via explicit closed-form witness
tables, whose verification conditions (finitely many linear inequalities and parity
conditions in $q$ and one class parameter) are discharged completely in the **Lean
formalization** (`LeanFormalizationS5/`, no `sorry`, standard axioms only), which is
the verification of record for the full theorem. Everything below was additionally
machine-verified for every even $q \in [6, 52]$ ($n \le 565$) by three independently
implemented checkers.

Throughout, $q \ge 6$ is even, so $n = 11q-7$ is **odd**, $h := \lfloor n/2 \rfloor =
(11q-8)/2$, and every element of the short set $S := \{q\} \cup E$ is **even**. These
two parity facts carry the whole clique argument.

## 1. $\omega(G) \le 4$

Work with *gaps* (arc lengths). If $k$ vertices form a clique, list them in cyclic
order and let $g_1, \dots, g_k \in (0, n)$ be the consecutive arc lengths: then
$\sum g_i = n$, and every sum of cyclically consecutive gaps must be an *edge-gap*,
i.e. lie in
$$\hat G \;=\; D \cup (n - D) \;=\; \{q\} \cup E \cup [\,4q-3,\ 7q-4\,] \cup
\{\text{odds } 8q-3 .. 9q-5\} \cup \{10q-7\},$$
which is symmetric under $g \mapsto n - g$; the middle interval is $T \cup (n-T)$,
contiguous because $n - h = h+1$. Call gaps *short* ($S$, all even), *medium*
($M$-range $[4q-3, 7q-4]$), *long* (odds $[8q-3, 9q-5]$), or *huge* ($10q-7$).

Suppose five gaps $g_1, \dots, g_5 \in \hat G$ sum to $n$.

1. **No gap is $10q-7$**: the other four would sum to $q$, but each is $\ge q$.
2. **At most one gap is medium, none long with the rest short except case (b):**
   two mediums plus three shorts already sum to at least $(8q-6) + 3q = 11q - 6 = n+1$;
   a long plus a medium is $\ge 12q - 6 > n$; two longs is $\ge 16q - 6 > n$. So the
   multiset of gaps is one of: (a) five shorts; (b) one long + four shorts; (c) one
   medium + four shorts. (Note the two-medium case overshoots $n$ by exactly $1$ —
   the family sits on this coincidence.)
3. **Case (a)** is impossible: five even numbers cannot sum to the odd $n$.
4. **Case (b)** is impossible: the four shorts would sum to
   $n - \text{long} \in [2q-2,\, 3q-4]$, but four shorts sum to $\ge 4q$.
5. **Case (c).** The four shorts sum to $n - M \in [4q-3, 7q-4]$; that sum is even, so
   the medium gap $M$ is odd. Write the cyclic order as $(M, s_1, s_2, s_3, s_4)$. The
   three internal pair-sums $s_i + s_{i+1}$ must lie in $\hat G$. A sum of two shorts is
   even and lies in $[2q, 6q-8]$; the even members of $\hat G$ in that range are $E$
   itself (all $\le 3q-4$) and the evens of $[4q-2, 6q-8]$. Checking the pair types:
   * $q + q = 2q \in E$: allowed.
   * $q + e$ for $e \in E$ lies in $[3q-2, 4q-4]$ — a hole of $\hat G$: **forbidden**.
   * $e + e'$ lies in $[4q-4, 6q-8]$: allowed iff $\ge 4q-2$, i.e. unless
     $e = e' = 2q-2$.

   Since a $q$-gap may neighbour only $q$-gaps among the shorts, the path
   $s_1 s_2 s_3 s_4$ is all-$q$ or all-$E$. All-$E$ sums to $\ge 4(2q-2) = 8q-8 > 7q-4$:
   contradiction. All-$q$ sums to $4q$, forcing $M = 7q-7$ (odd, in range) — but then
   the two boundary pair-sums $(M, s_1)$ and $(s_4, M)$ equal $8q-7$, odd and inside
   the hole $(7q-4,\ 8q-3)$ of $\hat G$: **forbidden**. $\blacksquare$

The taxonomy also shows which $K_4$'s exist (needed for saturation): e.g. gap patterns
$(e_1, e_2, e_3 \mid M)$ with all $e_i \in E$ survive, and these supply the
addition-witness triangles below.

## 2. $\alpha(G) = q + 1$

Every non-distance is $\le 4q-4$ (the top interval reaches $\lfloor n/2 \rfloor$), so
in an independent set all pairwise circular distances are $\le d_{\max} := 4q-4$. Note
$n < 3\,d_{\max}$, so such a set need **not** lie in a single short arc; there are
exactly two configurations.

Let $S$ be independent with $|S| \ge 2$; translate so $\min S = 0$ and let
$\delta = \max S$ (values in $[0, n-1]$). Each $x \in S$ is at circular distance
$\le d_{\max}$ from $0$, so $x \le 4q-4$ or $x \ge n - (4q-4) = 7q-3$, and similarly
for $\delta - x$. Hence $\delta \le 4q-4$ (Case A) or $\delta \in [7q-3, 8q-8]$
(Case B).

**Case A.** $S \subseteq [0, 4q-4]$, all internal differences are $< \lfloor n/2
\rfloor$, and the forbidden differences are exactly $D \cap [1, 4q-4] = \{q\} \cup E$.
The Window Lemma below gives $|S| \le q+1$.

**Case B.** Put $u = \delta - (7q-3) \in [0, q-5]$. Intersecting the two constraints
on $x$ and on $\delta - x$ leaves exactly three blocks
$$B_1 = [0, u], \qquad B_2 = [3q+1+u,\ 4q-4], \qquad B_3 = [7q-3,\ 7q-3+u],$$
with $|B_1| = |B_3| = u+1$ and $|B_2| = q-4-u$. Differences inside blocks and between
$B_1$–$B_2$, $B_2$–$B_3$ all land in $[1, q-5] \cup [3q+1, 4q-4]$, which contains no
distances. The only live constraint is $B_1$–$B_3$: for $i \in S \cap B_1$ and
$7q-3+j \in S \cap B_3$ the difference must avoid the adjacency band, which forces
$i \le j$; hence $|S \cap B_1| + |S \cap B_3| \le u + 2$ and
$$|S| \;\le\; (u+2) + (q-4-u) \;=\; q-2 \;<\; q+1.$$
(The bound $q-2$ is attained at every $q$ tested, so Case B is a genuine second
configuration, not an artifact.)

**Window Lemma.** *For even $q \ge 6$, the maximum size of $A \subseteq [0, 4q-4]$
with no two elements differing by $q$ or by an even number in $[2q-2, 3q-4]$ is
exactly $q+1$.*

*Proof.* Write $x = rq + c$ with row $r \in \{0,1,2,3\}$ and column $c \in [0, q-1]$
(row 3 exists only for $c \le q-4$). Since $q$ and every element of $E$ are even, every
forbidden difference preserves column parity, so the conflict graph splits into an
even-column part and an odd-column part, and the maximum splits as a sum. Index each
parity class by $j = 0..m-1$, $m = q/2$ (column $2j$, resp. $2j+1$), and let
$A_r \subseteq [0, m-1]$ be the indices occupied in row $r$. Row 3 is available for
$j \le m-2$ in the even class but only $j \le m-3$ in the odd class (column $q-2$ is
even; $q-3$ is odd and exceeds $q-4$) — this asymmetry is the whole "$+1$". The
forbidden differences translate to:

* (D) $A_0, A_1, A_2$ pairwise disjoint and $A_1, A_2, A_3$ pairwise disjoint
  (differences $q$ and $2q$): a column holds at most rows $\{0, 3\}$ together.
* ($\gamma$) $i \in A_0$, $k \in A_2$ forbidden iff $k \ge i-1$, except the single
  pair $(i,k) = (0, m-1)$.
* ($\beta$) $i \in A_1$, $k \in A_3$ forbidden iff $k \ge i-1$.
* ($\alpha$) $i \in A_0$, $k \in A_3$ forbidden iff $k \le i-2$.
* ($\varepsilon$) $0 \in A_0$ with $m-1 \in A_1$ forbidden; $0 \in A_1$ with
  $m-1 \in A_2$ forbidden (the two wrap edges of difference $2q-2$).

Let $a, b, c, d$ be the four sizes and $M = m-2$ (even class) resp. $m-3$ (odd class).
If $A_0 = \emptyset$ (or $A_3 = \emptyset$), three pairwise disjoint subsets of
$[0, m-1]$ give total $\le m$. Otherwise set $i_0 = \min A_0$, $i_1 = \max A_0$. By
($\alpha$), $A_3 \subseteq [i_1 - 1, M]$; by ($\gamma$), $A_2 \subseteq [0, i_0 - 2]$
unless $A_0 = \{0\}$; by ($\beta$), if $A_1 \ne \emptyset$ with $j_0 = \min A_1$ then
$A_3 \subseteq [0, j_0 - 2]$, so $A_3$ and $A_1$ are separated by the unused index
$j_0 - 1$ and $b + d \le m - i_1$ (also when $A_1 = \emptyset$ in the bounded cases).
Three cases:

* $i_0 \ge 1$: index $i_0 - 1$ lies in neither $A_0$ nor $A_2$, so $a + c \le i_1$,
  total $\le i_1 + (m - i_1) = m$.
* $i_0 = 0$, $A_0 \ne \{0\}$: then $c = 0$ (the ($\gamma$) exception needs
  $A_0 \subseteq \{0\}$) and $a \le i_1 + 1$; by ($\varepsilon$), $m-1 \notin A_1$, so
  $b + d \le m - 1 - i_1$ when $A_1 \ne \emptyset$ (total $\le m$); if $A_1 = \emptyset$
  then $d \le M - i_1 + 2$, total $\le m+1$ (even class) resp. $m$ (odd class).
* $A_0 = \{0\}$: $a = 1$, $A_2 \subseteq \{m-1\}$ so $c \le 1$; if $A_1 \ne \emptyset$
  the total is $\le m$; if $A_1 = \emptyset$ then $d \le M+1$, total $m+1$ (even)
  resp. $m$ (odd).

So the even class contributes $\le m+1$, the odd class $\le m$, and the window maximum
is $\le q+1$; the set $\{0\} \cup [3q-3, 4q-4]$ attains it. $\blacksquare$

Finally $\alpha \ge q+1$ follows from double saturation itself (a removal witness plus
an endpoint), so $\alpha(G) = q+1 = t-1$ exactly.

## 3. Saturation: the witness tables

For a circulant it suffices to certify the classes $\{0, d\}$: translation
$x \mapsto x + u$ and negation $x \mapsto -x$ transport witnesses to any pair.

**Removal (edge-minimality).** For $d \in D$, an independent $q$-set $W$ inside
$V \setminus (N[0] \cup N[d])$; then $W \cup \{0, d\}$ is an independent $(q+2)$-set
after the edge is deleted. Every $W$ below is a *maximum* independent set of $G$
restricted appropriately ($|W \cup \{0\}| = \alpha$) — this rigidity is what makes the
closed forms possible. With classes $d = 2q-2+2i$ ($0 \le i \le q/2 - 1$) and
$d = 4q-3+2j$ / $4q-2+2j$ in $T$:

| class | $d$ | witness $W$ (all sets have exactly $q$ elements) |
|---|---|---|
| singleton | $q$ | $[1, q-2] \cup \{4q-5,\ n-1\}$ |
| $E$, $i=0$ | $2q-2$ | $[1, q-3] \cup \{4q-6,\ 4q-5,\ n-1\}$ |
| $E$, $i=1$ | $2q$ | $\{1\} \cup [3, q-2] \cup \{q+2,\ 4q-5,\ n-1\}$ |
| $E$, $i\ge 2$ | $2q-2+2i$ | $\{1,3,\dots,q-3\} \cup \{q+2i, q+2i+2, \dots, 2q-4\} \cup \{3q-2\} \cup \{3q, 3q+2, \dots, 3q+2i-4\} \cup \{4q-5,\ n-1\}$ |
| $T$ start | $4q-3$ | $[1, q-1] \cup \{4q-4\}$ |
| $T$ odd, $j\ge 1$ | $4q-3+2j$ | $\{2j+1, 2j+3, \dots, 2j+q-1\} \cup \{3q-2, 3q, \dots, 4q-4\}$ |
| $T$ even, $j=0$ | $4q-2$ | $[2, q-1] \cup \{q+1,\ 4q-4\}$ |
| $T$ even, $1 \le j \le q/2$ | $4q-2+2j$ | $\{7q-3+2k : 0 \le k < j\} \cup [7q-4+2j,\ 8q-4] \cup \{8q-4+2k : 1 \le k < j\}$ |
| $T$ even, $j > q/2$ | $4q-2+2j$ | $\{7q-3+2k : 0 \le k < q/2\} \cup \{7q-4+2j+2k : 0 \le k < q/2\}$ |

**Addition (edge-maximality).** For each non-distance $d$, a triangle inside
$N(0) \cap N(d)$; with the added edge, $\{0, d\}$ plus the triangle is a $K_5$.

| class | $d$ | witness triangle |
|---|---|---|
| small odd | odd, $1 \le d \le q-1$ | $\{4q-3+d,\ 5q-3+d,\ 6q-3+d\}$ |
| small even / $E$-hole | even $2 \le d \le q-2$, or odd $2q-1 \le d \le 3q-5$ | $\{d+2q-2,\ d+4q-2,\ d+6q-2\}$ |
| mid odd | odd, $q+1 \le d \le 2q-3$ | $\{4q-3,\ 6q-5,\ 8q-3\}$ (constant in $d$) |
| mid even | even, $q+2 \le d \le 2q-4$ | $\{4q-2,\ 6q-4,\ n-q\}$ (constant in $d$) |
| high odd | odd, $3q-3 \le d \le 4q-4$ | $\{d+q,\ d+2q,\ n-q\}$ |
| high even | even, $3q \le d \le 4q-4$ | $\{q,\ d+2q-2,\ n-q\}$ |
| boundary | $d = 3q-2$ | $\{q,\ d+2q,\ n-q\}$ |

Each cell's verification is a fixed conjunction of linear inequalities and parity
conditions in $(q, i/j\text{ or }d)$. Two samples (the pattern is uniform):

* *Shift triangle* $\{d+2q-2, d+4q-2, d+6q-2\}$, even $d \in [2, q-2]$: internal
  differences $2q, 2q, 4q$ with $2q \in E$ and $4q \in T$; distances to $0$ are
  $d+2q-2 \in E$, $d+4q-2 \in T$, and $n-(d+6q-2) = 5q-5-d \in T$; distances to $d$
  are $2q-2 \in E$, $4q-2 \in T$, $n-(6q-2) = 5q-5 \in T$. All conditions hold for
  even $q \ge 6$.
* *Mid-odd triangle* $\{4q-3, 6q-5, 8q-3\}$: to $0$: $4q-3 \in T$,
  $n-(6q-5) = 5q-2 \in T$, $n-(8q-3) = 3q-4 \in E$; to $d$: $4q-3-d \in E$ (even since
  $d$ is odd), $6q-5-d \in [4q-2, 5q-6] \subseteq T$, $n-(8q-3-d) = 3q-4+d \in T$;
  internal: $2q-2, 2q+2 \in E$, $4q \in T$.

The complete transcription of all rows is carried out, machine-checked, in the Lean
formalization; the tables were additionally brute-force verified (adjacency built
directly from $D$) at every even $q \le 60$.

Three rows need their single case split ($E$ at $i \in \{0,1\}$ vs $i \ge 2$; $T$-even
at $j \le q/2$ vs $j > q/2$; high-even at $d = 3q-2$) because one formula's elements
would collide with $N(d)$ at a boundary — the same "substitution at the interval top"
phenomenon as in the $s=3$ family.

## 4. Why even $t$ only

For odd $q$, $n = 11q-7$ is even and step 3 of the clique argument fails: five short
gaps *can* sum to $n$ (at $q = 7$ the direct analog contains the $K_5$
$\{0, 12, 26, 38, 54\}$, gaps $(12, 14, 12, 16, 16)$ all short). Making the short block
odd-valued instead restores $K_5$-freeness but destroys the independence bound: with
all short forbidden differences odd, the even sublattice of the window is independent.
An odd-$t$ analog therefore needs a genuinely different frame; this, and whether
$11t-29$ is optimal for even $t \ge 12$, remain open.

## 5. Verification and provenance

The family was found by re-examining the $t = 8$ and $t = 10$ extremal graphs across
*all* multiplier images (the lex-min canonical forms hide the structure), extrapolating
the shared frame, and checking; discovery, the proofs of §1–§2 and the witness tables
are due to Claude (Anthropic) with verification runs on commodity hardware, and the
Lean formalization is by Aristotle (Harmonic) — three independent sorry-fill runs for
the goodness half, one each for maximality and minimality — merged and assembled as
described in `LeanFormalizationS5/README.md`. Direct DS verification was performed for
every even $q \in [6, 52]$ by three independently implemented checkers (a Python
bitset branch-and-bound, an igraph-based checker, and a C Tomita-style solver), and
the window/α claims by a further standalone checker to $q = 40$.
