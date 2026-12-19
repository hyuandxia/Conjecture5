# Roadmap: from Conjecture 5′ to Conjecture 5

This repository proves a qualitative, averaged, zero-sum version of
Conjecture 5. This roadmap records the gap to the original conjecture and the
open problems that would need to be settled to make further progress.

The goal of this file is to make the remaining work concrete and discussable.
It is deliberately conservative: a claim is listed as open unless there is a
Lean theorem in this repository or a precise reference below.

## What is already formalized

- Finite two-player zero-sum games.
- Equal-weight running averages of the mixed strategies (`histP`, `histQ`).
- Approximate best responses with error decomposed into network, search, and
  historical-opponent terms.
- Vanishing of the three error components.
- Qualitative convergence to ε-Nash, with no rate.

See [docs/STATEMENT.md](docs/STATEMENT.md) for the exact statement and
[docs/PROOF.md](docs/PROOF.md) for the proof outline.

## Open problems

### 1. Current-policy (last-iterate) convergence

The formal theorem proves convergence of the **historical average** strategies,
not of the current strategy `(p t, q t)`. This distinction matters.

Matching pennies is a finite two-player zero-sum game with a unique mixed Nash
equilibrium (both players randomize uniformly). Under exact fictitious play,
each player's per-round best response to the opponent's running average can
cycle between the two pure actions, while the running average converges. Thus
a unique Nash equilibrium does not rule out cycling of the current strategy.

Open tasks:

- formalize matching pennies and the cycling behavior;
- define a last-iterate convergence notion;
- investigate sufficient conditions for last-iterate convergence (for example
  regularization/smoothing of best responses, contraction or stability
  assumptions, or a different learning rule);
- decide whether the original Conjecture 5 is intended to be a last-iterate
  statement; if so, it needs additional hypotheses or a reformulation.

### 2. General-sum games

The formalization restricts to finite two-player zero-sum games. The original
Conjecture 5 only assumes a unique Nash equilibrium and does not restrict to
zero-sum games. A unique Nash equilibrium is not by itself a known sufficient
condition for fictitious-play convergence in general-sum games; standard
convergence results usually require additional structure (zero-sum, potential
games, dominance-solvable games, and related classes).

Open tasks:

- find general-sum counterexamples to the naive statement, or restrict the
  conjecture to a class with a fictitious-play property;
- formalize the relevant counterexample or a restricted convergence theorem;
- clarify which hypothesis replaces "zero-sum" in the original Conjecture 5.

### 3. Quantitative convergence rates

The original Conjecture 5 asserts that the convergence rate depends
polynomially on game complexity and exponentially on `1 / ε`. The formalization
does **not** prove a rate. `PolyExpConvergence` is defined in
`Conjecture5/Definitions.lean` and `polyExpConvergence_implies_convergence`
shows that it implies `ConvergesToEpsNash`, but `Conjecture5` itself uses only
`ConvergesToEpsNash`.

Open tasks:

- define precisely which rate is meant (payoff gap, exploitability/duality gap,
  or strategy distance) and what "game complexity" means;
- choose an algorithm: vanilla fictitious play, optimistic/smooth variants,
  CFR-style methods, or a specific AlphaZero-style implementation;
- prove a rate, or formalize a lower bound showing that a proposed rate is
  impossible.

A cautionary reference: for vanilla fictitious play in zero-sum games, the
worst-case rate can be slow and can depend on the dimension and tie-breaking.
Daskalakis and Pan gave a counterexample to Karlin's strong conjecture
([FOCS 2014](https://dl.acm.org/doi/10.1109/FOCS.2014.10)). Any rate claim
should specify the algorithm and the tie-breaking convention.

### 4. Concrete algorithm and error bounds

The current theorem is conditional on abstract error sequences. To obtain a
theorem about an actual AlphaZero-style algorithm, one must prove that the
algorithm satisfies the assumptions. This is a substantial program.

Open tasks:

- **Network approximation.** Decide whether the network approximates a value
  function or a policy. Universal approximation is usually stated for
  continuous functions, while best-response maps can be discontinuous. A
  value-function route may be more tractable.
- **Search.** In a finite game, MCTS depth is bounded by the game-tree depth.
  The formal `depth : ℕ → ℕ` is an abstract sequence, and the condition that
  depth eventually exceeds every bound is a modeling idealization. A literal
  finite-game model should use a simulation budget or a search-error bound
  instead of unbounded depth.
- **Opponents.** Standard AlphaZero uses current-policy self-play, not a pool of
  historical opponents. League/historical-opponent sampling is a different
  mechanism, and fictitious-play averaging is a third one. The formal
  `HistoricalOpponentCondition` is a fictitious-play-like averaging assumption.
  Specify the intended algorithm and prove the required error bound.
- **Forgetting.** The original clause "historical opponents prevent
  catastrophic forgetting" is not formalized in this repository. A future
  formalization would need a forgetting measure and a theorem relating the
  opponent-sampling scheme to it.

### 5. Unused hypotheses and statement cleanup

The final proof does not use `Condition1` (unique Nash equilibrium), the
universal-approximation conjunct of `CapacityCondition`, or the polynomial
growth bound in `MCTSCondition`. The rate notion `PolyExpConvergence` is not
part of `Conjecture5`.

Open tasks:

- add a variant of the main theorem without the unused hypotheses;
- decide whether to remove `Condition1` from the statement or strengthen the
  conclusion to convergence to the unique equilibrium;
- separate the qualitative theorem from the rate discussion in the
  documentation and in the Lean names;
- clean the current linter warnings (unused variables, deprecated `dif_pos`,
  `simpa`/`haveI` style suggestions) without changing the theorem.

### 6. Counterexamples and boundary cases

The value of a conjecture often becomes clearer through counterexamples. Some
natural boundary cases are:

- matching pennies: unique equilibrium, cycling of per-round best responses,
  convergence of averages;
- identity-payoff games: unique equilibrium but slow worst-case rates for
  fictitious play;
- general-sum games: failure of naive convergence claims;
- finite games with bounded search depth: the "unbounded depth" condition is
  not literally satisfiable.

Formalizing these examples would make the scope of the theorem precise and
would provide regression tests for future generalizations.

## Suggested order of attack

1. Formalize the matching-pennies counterexample to last-iterate convergence.
2. Add a status table to [docs/STATEMENT.md](docs/STATEMENT.md) (partially done)
   and keep it in sync with the Lean statements.
3. Refactor the statement to separate the qualitative average theorem from the
   unused hypotheses.
4. Choose a concrete algorithm and prove the error bounds for one mechanism at
   a time (network, search, opponents).
5. If a rate is desired, formulate a quantitative conjecture with explicit
   quantifiers and test it on small games before attempting a general proof.

## What would count as "solving Conjecture 5"?

There are several possible interpretations, and they require different work:

- **Qualitative, averaged, zero-sum:** essentially what this repository proves,
  under abstract error assumptions. A concrete algorithm would need to
  establish those assumptions.
- **Current-policy (last-iterate):** not proved here; matching pennies shows
  that additional hypotheses or a different algorithm are needed.
- **General-sum:** not proved here; uniqueness alone is not enough.
- **Quantitative rate:** not proved here; a specific algorithm and rate notion
  are needed.
- **Standard AlphaZero mechanism:** not proved here; the current-policy
  self-play, search, and opponent-sampling mechanisms need a separate model.

If the original Conjecture 5 is intended to cover all of these at once, it is
currently a research program rather than a single theorem. Splitting it into
the cases above is the most productive way to make progress.

## How to contribute

Open an issue or a draft pull request. See [CONTRIBUTING.md](CONTRIBUTING.md).
Each new main result should have a Lean theorem, a documentation note, and, if
applicable, a Comparator challenge.
