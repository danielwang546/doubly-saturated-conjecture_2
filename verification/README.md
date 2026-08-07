# Verification scripts

Every finite computation cited in the proof documents (`../proofs/`) is
reproducible from this directory. The scripts are deliberately redundant:
each major claim is checked by at least two independent implementations
(different algorithms, different authors of the code, different libraries),
and the C checker is independent of all the Python.

## Setup

```
pip install python-sat python-igraph
gcc -O3 -o checker checker.c
```

Only `chain_model.py` and `conj2_check.py` need PySAT; everything else is
pure Python 3 (no dependencies) except as noted. All scripts run on a laptop;
the full default sweeps take minutes, not hours.

## Theorem A (s = 3), odd case — `proofs/conjecture2_proof.md`

| script | what it checks | usage |
|---|---|---|
| `run_verify.py` / `verify_all.py` | for each odd `q`: the Lemma 0 isomorphism, triangle-freeness, the maximality witness table, and every deletion certificate (uniqueness of the violating pair included) | `python run_verify.py 15 17 19 ...` (`verify_all.py` is the library it drives) |
| `verify_doc_tables.py` | the exact parametric witness tables as *written in the proof document* (P3 section), swept over odd `q ∈ [15, 101]` | `python verify_doc_tables.py` (no args) |
| `line_lemma_cert.py` | builds the 17,167-state line-model automaton and validates the Line Lemma certificate (the one computation that is part of the proof rather than a sanity check) | `python line_lemma_cert.py` (no args) |
| `chain_model.py` | the pentagon-decomposition rule table against the literal adjacency of Circ(5q, D₂), via SAT | `python chain_model.py 15 17 ...` |
| `conj2_check.py` | independent end-to-end SAT verification (PySAT/CaDiCaL) that the paper's original construction is doubly saturated R(3,t)-good | `python conj2_check.py check 17 19 21 23`; `canon t` prints canonical forms |

## Theorem A (s = 3), even case — `proofs/even_theorem_proof.md`

| script | what it checks | usage |
|---|---|---|
| `even_verify.py` | every proof ingredient (f-table, sum-freeness, maximality witnesses, deletion templates with uniqueness and coverage) for even `Q` | `python even_verify.py` (defaults to even `Q ∈ [18, 100]`) or `python even_verify.py 18 20 ...` |
| `family_check.py` | the parity-doubling discovery route: doubles the odd-case base graph (odd `q ≥ 15`, giving `t = 2q+2`, `n = 10q`), validates the cross-set conditions, and emits candidate lines for the C checker | `python family_check.py 15 17 ...` |
| `checker.c` | exact bitset double-saturation checker, independent of all Python; reads candidate lines `n d1 d2 ...` on stdin, target `t` as argv[1] | `python family_check.py 15 \| ./checker 32` (expect `ds=1`) |

`checker.c` was used end-to-end for even `Q ∈ [18, 152]` and for the data
sweeps in `../data/`.

## Theorem B (s = 5, even t) — `proofs/s5_even_theorem_proof.md`

The three independent checkers used for Theorem B (a Python bitset
branch-and-bound, an igraph-based checker, and a C Tomita-style solver) ran
as part of the discovery pipeline; the family was verified directly for
every even `q ∈ [6, 52]` (n up to 565). The resulting graphs and
classifications are in `../data/` (see its README), and the complete proof —
which does not rest on those runs — is in the proof document and the Lean
development `../LeanFormalizationS5/`.

## Conventions

`q = t − 2` throughout, matching the proof documents (the even s = 3 proof
writes `Q` for the same quantity). Scripts print one line per parameter
value; anything other than an OK/True/ALL OK line is a failure and should be
reported.
