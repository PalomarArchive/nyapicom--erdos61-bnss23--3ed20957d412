module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 61: the bound `exp(c √(log n · log log n))`

Bucić, Nguyen, Scott and Seymour (*Induced subgraph density. I. A loglog step towards
Erdős–Hajnal*, arXiv:2301.10147) proved that for every graph `H` there is `c > 0` such that every
graph on `n` vertices with no induced copy of `H` has a clique or an independent set of size at
least `exp(c √(log n · log log n))` for large `n` (erdosproblems.com/61).

The statement is `Erdos61.erdos_61.variants.bnss23` of google-deepmind/formal-conjectures, with
that repository's `Erdos61.IsErdosHajnalLowerBound` repeated below so that it depends on Mathlib
only.
-/

@[expose] public section

open Filter SimpleGraph Real

namespace Erdos61BNSS

/-- `f` is an Erdős–Hajnal lower bound for `H`: for all large `n`, every graph on `Fin n` with
no induced copy of `H` has a clique or an independent set of size at least `f n`. -/
def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/-- **Bucić–Nguyen–Scott–Seymour (2023).** For every graph `H` there is `c > 0` such that
`exp(c √(log n · log log n))` is an Erdős–Hajnal lower bound for `H`. -/
theorem bnss23 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H
        (fun n : ℕ => exp (c * sqrt (log n * log (log n)))) := by
  sorry

end Erdos61BNSS
