# Conjecture 5 and Lean Version Conjecture 5′

## Original Conjecture

> **Conjecture 5 (Deep Self-Play Convergence Conditions).** AlphaZero-style self-play converges to an ϵ-Nash equilibrium if:
>
> 1. The game has a unique Nash equilibrium (rules out cycling).
> 2. The network has sufficient capacity (universal approximation).
> 3. MCTS provides polynomial-depth lookahead.
> 4. Historical opponents prevent catastrophic forgetting.
>
> The convergence rate depends polynomially on game complexity and exponentially on 1/ϵ.

## Lean Version Conjecture 5′

> **Conjecture 5′ (Lean version).** In a finite two-player zero-sum game, deep self-play converges to an ε-Nash equilibrium if:
>
> 1. The game has a unique Nash equilibrium.
> 2. The network has sufficient capacity (universal approximation), and the network approximation error eventually tends to zero.
> 3. The search depth of MCTS eventually has no upper bound, grows at most polynomially in the number of rounds, and the search error tends to zero as the search depth increases.
> 4. The training opponent's mixed strategy is sufficiently close to the equal-weight average of its mixed strategies from the start through the current round, and this approximation error eventually tends to zero.
> 5. The mixed strategy selected in each round is an approximate best response to the training opponent, with approximation error bounded by the sum of the network approximation error, the search error, and the historical-opponent error.
>
> Then, for every ε > 0, there exists a round T such that from round T onward, the pair consisting of the equal-weight averages of each player's mixed strategies from the start through the current round satisfies: either player can gain at most ε in average payoff by unilaterally switching to another mixed strategy. No convergence rate is asserted.
