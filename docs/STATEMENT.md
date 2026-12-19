# Statement and scope

The original concise note is preserved as
[conjecture5_lean_variant_concise.md](conjecture5_lean_variant_concise.md).

## Original Conjecture 5

> **Conjecture 5 (Deep Self-Play Convergence Conditions).** AlphaZero-style
> self-play converges to an ϵ-Nash equilibrium if:
>
> 1. The game has a unique Nash equilibrium (rules out cycling).
> 2. The network has sufficient capacity (universal approximation).
> 3. MCTS provides polynomial-depth lookahead.
> 4. Historical opponents prevent catastrophic forgetting.
>
> The convergence rate depends polynomially on game complexity and
> exponentially on 1/ϵ.

## Lean Version Conjecture 5′

> **Conjecture 5′ (Lean version).** In a finite two-player zero-sum game, deep
> self-play converges to an ε-Nash equilibrium if:
>
> 1. The game has a unique Nash equilibrium.
> 2. The network has sufficient capacity (universal approximation), and the
>    network approximation error eventually tends to zero.
> 3. The search depth of MCTS eventually has no upper bound, grows at most
>    polynomially in the number of rounds, and the search error tends to zero as
>    the search depth increases.
> 4. The training opponent's mixed strategy is sufficiently close to the
>    equal-weight average of its mixed strategies from the start through the
>    current round, and this approximation error eventually tends to zero.
> 5. The mixed strategy selected in each round is an approximate best response
>    to the training opponent, with approximation error bounded by the sum of
>    the network approximation error, the search error, and the
>    historical-opponent error.
>
> Then, for every ε > 0, there exists a round T such that from round T onward,
> the pair consisting of the equal-weight averages of each player's mixed
> strategies from the start through the current round satisfies: either player
> can gain at most ε in average payoff by unilaterally switching to another
> mixed strategy. No convergence rate is asserted.

A Chinese translation is available in [STATEMENT_zh.md](STATEMENT_zh.md).

## Formal statement in Lean

The Lean definitions are in
[`Conjecture5/Definitions.lean`](../Conjecture5/Definitions.lean). The main
objects are:

- `Mix X`: a probability distribution on a finite type `X`.
- `payoff u p q`: player 1's expected payoff for mixed strategies `p : Mix A`
  and `q : Mix B`; player 2's best response is to minimize this payoff.
- `IsEtaBestResponse1`, `IsEtaBestResponse2`: approximate best responses.
- `IsEpsNash`, `IsNash`, `UniqueNash`: the equilibrium notions.
- `SelfPlayRun u`: a full self-play run, containing
  - `p : ℕ → Mix A`, `q : ℕ → Mix B` (the strategies chosen in each round);
  - `oppP : ℕ → Mix A`, `oppQ : ℕ → Mix B` (the training opponents);
  - `depth : ℕ → ℕ` (the search depth);
  - `netErr`, `mctsErr`, `histErr : ℕ → ℝ` (the three error components);
  - `update1`, `update2`: each round's strategy is an approximate best response
    to the training opponent, with error at most
    `netErr (t + 1) + mctsErr (depth (t + 1)) + histErr t`.
- `histP r t`, `histQ r t`: equal-weight averages of `p` and `q` over rounds
  `0, …, t`.
- `ConvergesToEpsNash u r`: for every `ε > 0`, eventually `(histP r t, histQ r t)`
  is `ε`-Nash.
- `Condition1 u`: `UniqueNash u`.
- `CapacityCondition u r`:
  - `netErr t → 0`;
  - there exist sequences of network strategy sets satisfying a universal
    approximation property (`HasUniversalApproximation`).
- `MCTSCondition r`:
  - `mctsErr d → 0` as `d → ∞`;
  - for every `D`, eventually `depth t ≥ D`;
  - there exist `c > 0` and `k` such that `depth t ≤ c (t + 1)^k` for all `t`.
- `HistoricalOpponentCondition u r`:
  - for every `t`, the training opponent's payoffs are within `histErr t` of
    the payoffs of the historical average;
  - `histErr t → 0`.
- `Conjecture5 u r` is the implication
  `Condition1 u → CapacityCondition u r → MCTSCondition r →
  HistoricalOpponentCondition u r → ConvergesToEpsNash u r`.

The main theorem is:

```lean
theorem conjecture5 {A B : Type*} [Fintype A] [Fintype B]
    (u : A → B → ℝ) (r : SelfPlayRun u) : Conjecture5 u r
```

It is proved in [`Conjecture5/Proof.lean`](../Conjecture5/Proof.lean).

## Mapping between Conjecture 5 and the formalization

| Clause of Conjecture 5 | Formal representation | Status |
| --- | --- | --- |
| Unique Nash equilibrium | `Condition1 u` (`UniqueNash u`) | Formalized. The final proof does not use this hypothesis. |
| Network capacity / universal approximation | `CapacityCondition u r`, combining `netErr → 0` and `HasUniversalApproximation` | Formalized. The proof uses `netErr → 0`; the universal-approximation conjunct is not used. |
| MCTS polynomial-depth lookahead | `MCTSCondition r`, with an abstract depth sequence `depth : ℕ → ℕ` | Formalized. The proof uses `mctsErr → 0` and the eventual lower bound on `depth`; the polynomial upper bound is not used. In a literal finite game, MCTS depth is bounded by the game-tree depth, so the "unbounded depth" condition is a modeling idealization. |
| Historical opponents prevent forgetting | `HistoricalOpponentCondition u r`: training opponent's payoffs are close to those of the historical average, and `histErr → 0` | Formalized as a fictitious-play-like averaging assumption, not as an opponent-sampling or forgetting-prevention mechanism. |
| Convergence to ε-Nash | `ConvergesToEpsNash u r` for `(histP r t, histQ r t)` | Proved, qualitatively. |
| Convergence rate | `PolyExpConvergence u r` is defined but is **not** part of `Conjecture5`; no rate is proved. | Not proved. |
| "Would rule out cycling" | The conclusion concerns the historical average, not the current strategy. | The current strategy can cycle even with a unique equilibrium (matching pennies); the average is what is proved to converge. |
| Game class | Finite two-player zero-sum (`u : A → B → ℝ`, `Fintype A`, `Fintype B`) | Restricted relative to a general game. |

## What this repository establishes

The repository proves a conditional qualitative theorem: if a run satisfies the
formalized network, search, and historical-opponent error conditions, then the
equal-weight average strategies converge to ε-Nash. The theorem is conditional
on the existence of such a run; it does not construct a run or verify that a
particular AlphaZero-style algorithm satisfies the conditions.

## What this repository does not establish

- It does not prove the original Conjecture 5 as stated, including its
  convergence-rate claim.
- It does not prove convergence of the current network or current policy.
- It does not cover general-sum games.
- It does not formalize the standard AlphaZero mechanism of current-policy
  self-play, league/historical-opponent sampling, or catastrophic forgetting.
- It does not prove that the abstract depth sequence is realizable in a finite
  game.

The open problems and a suggested order of attack are listed in
[ROADMAP.md](../ROADMAP.md).
