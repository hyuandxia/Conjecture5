import Conjecture5.Definitions

/-!
# Comparator challenge: Conjecture 5′

This file states the main theorem of the repository with a `sorry` placeholder.
It is the trusted challenge statement for Comparator. The solution is the root
`Conjecture5` library, which imports `Conjecture5.Proof`.

The formal specification is in `Conjecture5.Definitions`. The proof development
is kept separate in `Conjecture5.Proof`.
-/

open scoped BigOperators
open Finset

namespace DeepSelfPlay

/-- Conjecture 5′: qualitative convergence of the equal-weight average
strategies to ε-Nash. This is the statement proved by
`DeepSelfPlay.conjecture5` in `Conjecture5.Proof`. -/
theorem conjecture5 {A B : Type*} [Fintype A] [Fintype B]
    (u : A → B → ℝ) (r : SelfPlayRun u) : Conjecture5 u r := by
  sorry

end DeepSelfPlay
