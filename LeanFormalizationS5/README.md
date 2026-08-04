# Merged Lean formalization: DS R(5,t)-good circulants for all even t >= 8

Merge of the three Aristotle sorry-fill results (goodness a776615f,
saturation f0884188, removal 01c33086; all COMPLETE, standard axioms only)
plus the hand-written assembly S5Main.lean.

Layout (namespace DoublySaturated throughout, mathlib v4.28.0):
  RequestProject/S5Defs.lean       shared definitions (verbatim from all
                                   three parts; byte-identical across them)
  RequestProject/S5Goodness.lean   G5_cliqueFree, window_lemma, G5_no_indep,
                                   G5_isRST          (from project a776615f)
  RequestProject/S5Saturation.lean G5_saturated      (from project f0884188)
  RequestProject/S5Removal.lean    G5_deletion_critical (from 01c33086;
                                   two auxiliaries renamed to avoid
                                   collisions: cyclicNorm_neg ->
                                   cyclicNorm_neg_rm, G5_adj_add ->
                                   G5_adj_add_rm — statements unchanged)
  RequestProject/S5Main.lean       dsat_G5, dsat5_t (assembly, NEW — the
                                   one file not yet compiled anywhere)

Audit performed before merging (cloud session 2026-08-04):
  * all shared definitions byte-identical to the submitted skeletons in all
    three results; all six main theorem signatures byte-identical;
  * no sorry / admit / axiom / native_decide / unsafe / implemented_by
    anywhere; only maxHeartbeats/maxRecDepth bumps;
  * identical lean-toolchain (v4.28.0) and mathlib rev across the parts;
  * remaining duplicate declarations after merge: none.

TO VALIDATE (on the host): lake exe cache get && lake build, then check the
#print axioms output in S5Main.lean shows only propext, Classical.choice,
Quot.sound for dsat_G5/dsat5_t. The three part files compiled cleanly in
their own projects with byte-identical defs, so any breakage should be
confined to S5Main.lean (fix in place; the proof mirrors the s=3 Main.lean
assembly) or to file-splitting artifacts (variable/section scoping).

Spare verified copies: the other two complete goodness runs (d67154a4,
15bec8b1) are in aristotle_submit/results/ as independent backups.
