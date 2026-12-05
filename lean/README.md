# Lean mechanization

Lean 4 (`v4.37.0-rc1`) with Mathlib. Build from this directory with `lake build`; do not run `lake update`.

| Paper | Lean name | File |
|---|---|---|
| Tape lemma | `Interactions.run_eq_run_root` | `Interactions/Scheme.lean` |
| Soundness theorem | `Interactions.soundness` | `Interactions/Adequacy.lean` |
| Completeness theorem | `Interactions.completeness` | `Interactions/Completeness.lean` |
| Exact characterization | `Interactions.supported_iff_exists` | `Interactions/Completeness.lean` |

`Interactions/Axioms.lean` prints the axioms that each statement uses.

Numbers in the comments of the Lean files refer to a longer proofs document that is not part of this
repository. Its Theorem 5.2 is the soundness theorem of the paper, its Theorem 6.6 the completeness theorem, and
its Corollary 6.7 the exact characterization.
