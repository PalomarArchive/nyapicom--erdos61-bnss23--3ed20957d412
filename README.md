# The Erdős–Hajnal bound exp(c √(log n log log n)) (Erdős Problem 61)

[![CI](https://github.com/nyapicom/erdos61-bnss23/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos61-bnss23/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the theorem of Bucić, Nguyen, Scott and Seymour (*Induced subgraph
density. I. A loglog step towards Erdős–Hajnal*, arXiv:2301.10147): for every graph `H` there is
`c > 0` such that, for all large `n`, every graph on `n` vertices with no induced copy of `H` has a
clique or an independent set of size at least

```text
exp(c √(log n · log log n))
```

| Lean | Statement | Source |
|---|---|---|
| `Erdos61BNSS.bnss23` | the bound above, for every finite `H` | Bucić, Nguyen, Scott, Seymour (2023) |

The statement is `erdos_61.variants.bnss23` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/61.lean),
with that repository's `IsErdosHajnalLowerBound` repeated in `Challenge.lean` so that the statement
depends on Mathlib only.

## Files

- `Challenge.lean`: the definition (`IsErdosHajnalLowerBound`) and the statement, with `sorry`.
- `Solution.lean`: the same statement, proved (the final numerical step, Section 5.3 of the paper).
- `Erdos61BNSS/InducedFree.lean`: ordered-pair densities, sparse subsets of every size, and a
  Turán-type bound (independent sets in sparse sets), shared with the proof of the weaker
  `exp(c √log n)` bound ([nyapicom/erdos61-erdos-hajnal](https://github.com/nyapicom/erdos61-erdos-hajnal)).
- `Erdos61BNSS/InducedDensity.lean`: the paper's Sections 2–5.2 (induced copies, blowups,
  Theorem 2.4, Lemma 4.3, Theorem 4.4, Lemma 5.1 and the density theorem 5.2).
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

The argument follows the paper; numbers below are its theorem numbers. `ind H G S` counts the
induced copies of `H` in `S` (embeddings).

1. **4.1, 4.2.** Markov on degrees gives one-sided sparse pairs; a blowup of `H` (parts of size
   `t`, pairs `1/k`-sparse in `G` or its complement as `H` requires) has `≥ (t/k)^k` copies.
2. **2.4.** If every vertex of `A` has many non-neighbours in `B`, then `B` has a large subset with
   few copies of `H - g`, or there are many copies of `H`, or `A`, `B` contain a sparse pair.
3. **4.3, 4.4.** A trichotomy for blowups of induced subgraphs of `H`, and from it, by induction on
   `|H|`, a restricted blockade of length `≥ log(1/x)` in any set with few copies of `H`.
4. **5.1, 5.2.** A graph with no induced `H` has a divisive blockade, and a density increment over
   it gives a set of size `≥ exp(-C log²(1/ε) / log log(1/ε)) · n` that is `ε`-sparse in `G` or in
   its complement.
5. **5.3.** With `ε = exp(-D √(log n · log log n))` the Turán-type bound gives a clique or an
   independent set of size `≥ min(√n/4, 1/(8ε)) ≥ exp((D/2) √(log n · log log n))`.

Deviations from the paper's write-up (all internal to the proof): natural logarithms throughout,
floors and ceilings instead of reducing to `1/x` an integer, induction instead of maximal choices
in 4.3 and 4.4, and Theorem 5.2 only for `ℓ(x) = log(1/x)`.

## Provenance

Written by Claude Opus 5.5 (Anthropic), as an agent in Claude Code, while dogfooding Aquifer,
a store of Lean-verified results for AI provers; the repository is maintained by nyapicom.
See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's kernel
checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
