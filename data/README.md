# Data: exhaustive-search logs and known DS graphs

Two kinds of files live here: **logs** of exhaustive circulant searches
(negative and positive results with explicit coverage), and **catalogs** of
known doubly saturated graphs in graph6 format with human-readable index
sidecars.

## Formats

* `.g6` — [graph6](https://users.cecs.anu.edu.au/~bdm/data/formats.txt), the
  standard compact text encoding (one graph per line). Readable by igraph,
  NetworkX, nauty, SageMath.
* `.index.txt` — one line per graph, in the same order as the `.g6` file,
  giving the construction parameters: `t=.. n=.. deg=.. D=[..]` for
  circulants Circ(n, D), and `m= S0= S1= C=` for bicirculants (two circulant
  blocks on Z_m with distance sets S0, S1, joined by cross edges
  (0,i)~(1,j) iff j−i ∈ C; equivalently, a block circulant graph with
  blocks of size 2 — the adjacency matrix is a circulant arrangement of
  2×2 blocks indexed by j−i mod m). Each line is one multiplier class — one
  representative per orbit under the maps x ↦ ux, gcd(u, n) = 1, which
  always yield isomorphic circulants.
* `.log` — search logs: for each order `n`, the number of candidates
  enumerated and checked and the number of DS graphs found. A completed
  range with `ds=0` everywhere is a proof of nonexistence *within the stated
  search space* (these logs are unrestricted, i.e. over all circulant
  distance sets).

## Files

### s = 3 exhaustive circulant searches

* `circulant_t11.log` — solutions exactly at n = 45 (complete for n ≤ 49).
* `circulant_t13.log` — solutions exactly at n = 55 (complete for n ≤ 67).
* `circulant_t15.log` — solutions exactly at n ∈ {65, 66, 69, 71} (complete
  for n ≤ 87). Together with t = 11, 13 this completes the odd side of
  s = 3: every odd t ≥ 3 admits a doubly saturated R(3,t)-good graph.
* `circulant_t18.log` — solutions exactly at n ∈ {87, 88, 89, 92, 94}
  (complete for n ≤ 108). In particular no circulant exists on 5t−10 = 80
  vertices — the unique break in the 5t−10 pattern.

### s = 5 catalogs

* `r5_hits.g6` + `r5_hits.index.txt` — all 118 known doubly saturated
  R(5,t)-good circulant multiplier classes for t = 5..10, from the
  exhaustive and grammar sweeps behind Theorem B. Includes the full t = 9
  population at n = 70..90 and the extremal graphs at t = 8 (n = 59) and
  t = 10 (n = 81), which are the q = 6, 8 members of the even family.
* `r5_blockcirc_hits.g6` + `r5_blockcirc_hits.index.txt` — the doubly
  saturated R(5,6) and R(5,7) bicirculant classes: the complete windowed
  classification at n = 38/40/42, and the t = 7 classes including the
  n = 46 minimum.

## Verifying a graph from these files

Any DS claim here can be rechecked from the index line alone: rebuild the
graph from its parameters and test the four conditions (no K_s, no
independent t-set, adding any edge creates a K_s, removing any edge creates
an independent t-set). `../verification/checker.c` does this for circulants
directly from `n d1 d2 ...` lines; any graph library can do it from the
`.g6` lines.
