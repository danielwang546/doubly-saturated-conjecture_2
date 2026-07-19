/* Read candidate lines "n d1 d2 ..." from stdin; t as argv[1].
 * For each candidate circulant Circ(n,D) (already sum-free + covering):
 *   - check alpha(G) <= t-1 (via: no independent (t-1)-set among non-nbrs of 0)
 *   - check deletion-criticality: for each d in D, common non-nbrs of 0 and d
 *     contain an independent (t-2)-set.
 * Print "DS n d1 d2 ..." for doubly saturated ones.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 12 /* up to 768 vertices */
typedef unsigned long long u64;
typedef struct { u64 w[W]; } bs;

static int n;
static bs adj[768];

static inline void bset(bs *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline int bget(const bs *b, int i) { return (b->w[i >> 6] >> (i & 63)) & 1; }
static inline int bcount(const bs *b) {
    int c = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(b->w[i]);
    return c;
}
static inline void band(bs *r, const bs *a, const bs *b) {
    for (int i = 0; i < W; i++) r->w[i] = a->w[i] & b->w[i];
}
static inline void bandnot(bs *r, const bs *a, const bs *b) {
    for (int i = 0; i < W; i++) r->w[i] = a->w[i] & ~b->w[i];
}
static inline void bclr(bs *b, int i) { b->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int bfirst(const bs *b) {
    for (int i = 0; i < W; i++)
        if (b->w[i]) return i * 64 + __builtin_ctzll(b->w[i]);
    return -1;
}

/* greedy matching bound: alpha(S) <= |S| - matching_size */
static int matching_bound(const bs *Sp) {
    bs S = *Sp;
    int m = 0;
    bs tmp;
    for (int v = 0; v < n; v++) {
        if (!bget(&S, v)) continue;
        band(&tmp, &S, &adj[v]);
        int u = bfirst(&tmp);
        if (u != -1) {
            bclr(&S, v); bclr(&S, u);
            m++;
        }
    }
    return bcount(&S) + m; /* (|S| - 2m) + m = |S| - m */
}

/* does S contain an independent set of size k? */
static int exists_indep(bs S, int k) {
    if (k <= 0) return 1;
    int c = bcount(&S);
    if (c < k) return 0;
    if (matching_bound(&S) < k) return 0;
    /* pick vertex with max degree within S */
    int best = -1, bestdeg = -1;
    bs tmp;
    for (int v = 0; v < n; v++) {
        if (!bget(&S, v)) continue;
        band(&tmp, &S, &adj[v]);
        int dg = bcount(&tmp);
        if (dg > bestdeg) { bestdeg = dg; best = v; }
    }
    if (bestdeg == 0) return c >= k; /* S independent */
    /* branch on best: include or exclude */
    bs Sin;
    bandnot(&Sin, &S, &adj[best]);
    bclr(&Sin, best);
    if (exists_indep(Sin, k - 1)) return 1;
    bs Sex = S;
    bclr(&Sex, best);
    return exists_indep(Sex, k);
}

int main(int argc, char **argv) {
    int t = atoi(argv[1]);
    char line[2048];
    long long checked = 0, ds = 0;
    while (fgets(line, sizeof line, stdin)) {
        int D[256], nd = 0;
        char *p = line;
        int vals[300], nv = 0;
        while (*p) {
            while (*p == ' ' || *p == '\n') p++;
            if (!*p) break;
            vals[nv++] = (int)strtol(p, &p, 10);
        }
        if (nv < 2) continue;
        n = vals[0];
        for (int i = 1; i < nv; i++) D[nd++] = vals[i];
        checked++;
        memset(adj, 0, sizeof adj);
        for (int v = 0; v < n; v++)
            for (int i = 0; i < nd; i++) {
                bset(&adj[v], (v + D[i]) % n);
                bset(&adj[v], (v - D[i] % n + n) % n);
            }
        /* alpha <= t-1: no indep (t-1)-set among non-nbrs of 0 (excl 0) */
        bs S; memset(&S, 0, sizeof S);
        for (int v = 1; v < n; v++) if (!bget(&adj[0], v)) bset(&S, v);
        if (exists_indep(S, t - 1)) continue; /* alpha >= t */
        /* deletion criticality */
        int ok = 1;
        for (int i = 0; i < nd && ok; i++) {
            int d = D[i] % n;
            bs C; memset(&C, 0, sizeof C);
            for (int v = 0; v < n; v++)
                if (v != 0 && v != d && !bget(&adj[0], v) && !bget(&adj[d], v))
                    bset(&C, v);
            if (!exists_indep(C, t - 2)) ok = 0;
        }
        if (ok) {
            ds++;
            printf("DS %d", n);
            for (int i = 0; i < nd; i++) printf(" %d", D[i]);
            printf("\n");
            fflush(stdout);
        }
    }
    fprintf(stderr, "t=%d checked=%lld ds=%lld\n", t, checked, ds);
    return 0;
}
