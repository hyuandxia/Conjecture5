# Conjecture 5′: Lean formalization of a qualitative averaged version

This repository contains a Lean 4 formalization of a qualitative, averaged
version of Conjecture 5 on deep self-play. The formalized statement is
Conjecture 5′: in a finite two-player zero-sum game, if the training opponent
approximates the running average of its past strategies and the network,
search, and historical-opponent errors vanish, then the equal-weight average
strategies converge to ε-Nash.

The repository is intended as a base for collaboration on the original
Conjecture 5. It is **not** a proof of Conjecture 5 as originally stated. The
original convergence-rate claim, the current-policy interpretation, the
general-game case, and the standard AlphaZero mechanisms remain open, and in
some interpretations are false. See [ROADMAP.md](ROADMAP.md) and
[docs/STATEMENT.md](docs/STATEMENT.md).

## Main result

The main theorem is `DeepSelfPlay.conjecture5` in
[`Conjecture5/Proof.lean`](Conjecture5/Proof.lean). Its statement and the
definitions of the self-play run and the conditions are in
[`Conjecture5/Definitions.lean`](Conjecture5/Definitions.lean).

What is proved:

- finite two-player zero-sum games (`Fintype A`, `Fintype B`; payoff `u` to
  player 1, player 2 minimizes it);
- the conclusion concerns the equal-weight averages of each player's mixed
  strategies (`histP`, `histQ`);
- the proof uses the following assumptions:
  - network approximation error tends to zero (`CapacityCondition`);
  - MCTS search error tends to zero along a depth sequence that eventually
    exceeds every bound and grows at most polynomially (`MCTSCondition`);
  - historical-opponent error tends to zero (`HistoricalOpponentCondition`);
  - each round's strategy is an approximate best response to the training
    opponent, with error bounded by these three errors
    (`SelfPlayRun.update1`, `SelfPlayRun.update2`).

What is **not** proved:

- any convergence rate. `Conjecture5` uses `ConvergesToEpsNash`, not
  `PolyExpConvergence`; the latter is defined in the file but is not part of the
  final theorem;
- convergence of the current network or current policy (only the historical
  average);
- the general-sum case;
- the "historical opponents prevent catastrophic forgetting" mechanism;
- a literal finite-game interpretation of the unbounded search-depth condition;
- standard AlphaZero's current-policy self-play mechanism.

A precise map of what each clause of the original Conjecture 5 corresponds to
in the formalization is in [docs/STATEMENT.md](docs/STATEMENT.md). The proof
outline and a table of which hypotheses are actually used are in
[docs/PROOF.md](docs/PROOF.md).

## Building the formalization

The project uses Lean 4.37.0, Mathlib, and Lake. With
[elan](https://github.com/leanprover/elan) installed, fetch the Mathlib cache
and build:

```sh
lake exe cache get
lake build
```

To build the Comparator challenge module (which intentionally contains a
`sorry`):

```sh
lake build ComparatorChallenges
```

## Independent proof checking

The repository includes a Comparator challenge for the main theorem. On a Linux
machine with `bubblewrap` installed:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/Conjecture5.json
```

The challenge module contains the theorem statement with a `sorry`; the
solution is the root `Conjecture5` library. See
[ComparatorChallenges/README.md](ComparatorChallenges/README.md) for details.
The challenge currently imports the shared formal specification
`Conjecture5.Definitions`; the proof itself is kept separate in
`Conjecture5.Proof`.

## Repository layout

- [`Conjecture5/Definitions.lean`](Conjecture5/Definitions.lean): definitions and
  the statement of Conjecture 5.
- [`Conjecture5/Proof.lean`](Conjecture5/Proof.lean): the proof of
  `DeepSelfPlay.conjecture5`.
- [`Conjecture5.lean`](Conjecture5.lean): root module importing the proof.
- [`ComparatorChallenges/`](ComparatorChallenges): independent theorem
  statement and Comparator configuration.
- [`docs/`](docs): statement, proof outline, and a Chinese translation.
- [`ROADMAP.md`](ROADMAP.md): open problems and the path toward Conjecture 5.
- [`CONTRIBUTING.md`](CONTRIBUTING.md): build, style, and contribution
  conventions.

## Status

This is a formalized **qualitative, averaged, zero-sum** version of
Conjecture 5. It is a weakened surrogate, not the original Conjecture 5.

With Lean 4.37.0, both the main library and the Comparator challenge module
build successfully. The main theorem depends only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. The main proof contains no
`sorry` and no user-declared axioms.

The build currently emits linter warnings (unused variables, deprecated names,
and style suggestions). They do not affect correctness; cleaning them up is a
roadmap item.

## License

Apache License 2.0. See [LICENSE](LICENSE).

## Acknowledgements

The repository structure follows
[openai/NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler).
We thank the authors of Lean 4, Mathlib, Lake, and Comparator.
