# Proof outline and hypothesis usage

## Files

- [`Conjecture5/Definitions.lean`](../Conjecture5/Definitions.lean) contains the
  definitions, the four conditions, the statement `Conjecture5`, and a few
  auxiliary lemmas about error sequences and approximate best responses.
- [`Conjecture5/Proof.lean`](../Conjecture5/Proof.lean) contains the bulk of
  the proof and the final theorem `DeepSelfPlay.conjecture5`.

The main theorem is at `Conjecture5/Proof.lean:2406`:

```lean
theorem conjecture5 {A B : Type*} [Fintype A] [Fintype B]
    (u : A → B → ℝ) (r : SelfPlayRun u) : Conjecture5 u r
```

## Proof chain

The proof is a conditional reduction from the error assumptions to the
`ε`-Nash property of the historical averages.

1. **Round error tends to zero.**
   `roundErr r t = netErr (t + 1) + mctsErr (depth (t + 1)) + 3 * histErr t`
   (`Definitions.lean:432`). The lemma `roundErr_eventually_le`
   (`Definitions.lean:449`) combines:
   - `netErr → 0` from `CapacityCondition`;
   - `mctsErr → 0` along the depth sequence, using `mctsErr → 0` as an argument
     and `depth t → ∞` from `MCTSCondition`;
   - `histErr → 0` from `HistoricalOpponentCondition`.

2. **Approximate best responses to the training opponent become approximate
   best responses to the historical average.**
   `HistoricalOpponentCondition` bounds the payoff difference between the
   training opponent and the historical average by `histErr`. The lemmas
   `br_histQ` (`Definitions.lean:470`) and `br_histP`
   (`Definitions.lean:488`) combine this with `SelfPlayRun.update1` and
   `SelfPlayRun.update2` to obtain approximate best-response inequalities
   against `histQ r t` and `histP r t`, with error controlled by `roundErr`.

3. **The duality gap grows sublinearly.**
   `Proof.lean` develops an approximate system of cumulative payoffs
   (`ApproxSystem`, `rowCum`, `colCum`, and related objects). The finite
   horizon bound `finite_horizon_bound` (`Proof.lean:1583`) and the error bound
   `exists_eventually_errBound` (`Proof.lean:2310`) show that
   `dualityGap u r t ≤ ε * (t + 1)` eventually. This is packaged as
   `dualityGapTendstoZero_of_roundErr` (`Proof.lean:2354`).

4. **Duality gap implies ε-Nash.**
   `convergesToEpsNash_of_dualityGap` and
   `isEpsNash_of_dualityGap_le` convert the duality-gap estimate into
   `ConvergesToEpsNash u r`. The final theorem `conjecture5` composes steps
   1–3 with this conversion.

## Section map of `Conjecture5/Proof.lean`

| Section | Content |
| --- | --- |
| `ProofInfra` | the main proof development |
| `MixAux` | probability-simplex lemmas |
| `Vec` | finite maxima/minima and their properties |
| `Bound` | payoff bounds |
| `SystemDefs` | approximate-system definitions |
| `WeightedAvg` | weighted-average identities |
| `CrossIneq` | cross inequalities |
| `Eligibility` | eligibility and deletion machinery |
| `RestrictHelpers` | helpers for restricting mixed strategies |
| `SubPayoff` | payoff under subgames/restrictions |
| `RowDeletion` | row-deletion arguments |
| `SubPayoff2` | second round of subpayoff lemmas |
| `ColDeletion` | column-deletion arguments |
| `BaseAndAux` | base case and auxiliary estimates |
| `RunBridge` | the bridge from `roundErr` to the duality-gap limit |

## Which hypotheses are actually used

The formal statement includes more hypotheses than the final proof uses:

| Hypothesis | Used in the final proof? | Notes |
| --- | --- | --- |
| `Condition1` (`UniqueNash`) | **No** | The final theorem takes `h1 : Condition1 u` but the proof term does not use it. The result about averages does not need a unique equilibrium. |
| `CapacityCondition` | **Partly** | The proof uses the `netErr → 0` conjunct. The universal-approximation conjunct (`HasUniversalApproximation`) is not used. |
| `MCTSCondition` | **Partly** | The proof uses `mctsErr → 0` and the eventual lower bound on `depth`. The polynomial upper bound on `depth` is not used. |
| `HistoricalOpponentCondition` | **Yes** | Both the payoff-approximation conjunct and `histErr → 0` are used. |
| `SelfPlayRun.update1`, `update2` | **Yes** | These provide the per-round approximate best-response inequalities. |
| `PolyExpConvergence` | **No** | It is defined in `Definitions.lean` and is related to `ConvergesToEpsNash` by `polyExpConvergence_implies_convergence`, but it is not part of `Conjecture5`. |
| `ConvergesToEpsNash` | Yes (conclusion) | The final theorem proves the qualitative convergence of `(histP r t, histQ r t)`. |

This table is one of the reasons the statement is labeled a qualitative
surrogate: a future theorem could remove the unused hypotheses and obtain a
cleaner, stronger result. See [ROADMAP.md](../ROADMAP.md).

## Proof status

- The main proof contains no `sorry` and no user-declared axioms.
- The proof imports Mathlib.
- The expected trusted axioms of the Lean kernel are the standard ones
  (`propext`, `Classical.choice`, `Quot.sound`); the exact list can be checked
  with `#print axioms DeepSelfPlay.conjecture5`.
- The Comparator challenge module intentionally contains a `sorry`; it is not
  part of the main proof.

## Modeling caveats

- `SelfPlayRun` is an abstract sequence, not a concrete AlphaZero run. The
  theorem does not construct a run or prove that a specific algorithm satisfies
  the error assumptions.
- `depth : ℕ → ℕ` is an abstract search-depth parameter. In a finite game, MCTS
  depth is bounded by the game-tree depth; the formal condition that depth is
  eventually unbounded is therefore a modeling idealization, not a literal
  finite-game statement.
- `HistoricalOpponentCondition` is a fictitious-play-like averaging assumption.
  It is not the standard AlphaZero mechanism (current-policy self-play), nor a
  general historical-opponent-pool mechanism, nor a formalization of
  catastrophic-forgetting prevention.
