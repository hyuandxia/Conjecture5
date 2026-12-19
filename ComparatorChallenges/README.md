# Comparator challenge

This directory contains a Comparator challenge for the main theorem
`DeepSelfPlay.conjecture5`.

- `Conjecture5.lean` states the theorem with a `sorry` placeholder.
- `Conjecture5.json` is the Comparator configuration.
- The solution is the root `Conjecture5` library, which imports
  `Conjecture5.Proof`.
- The trusted formal specification is `Conjecture5.Definitions`.

## Running the check

Comparator is built into Lean 4.35 and later as `lake comparator`. It requires
`bubblewrap` on a Linux machine. From the repository root:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/Conjecture5.json
```

The command builds and exports the challenge and the solution, checks that the
solution's `DeepSelfPlay.conjecture5` has the same statement as the challenge,
and verifies that the proof uses only the permitted axioms.

The challenge module intentionally contains a `sorry`; this is expected. The
main `Conjecture5` library contains no `sorry`.

## Notes

- The challenge imports the shared formal specification
  `Conjecture5.Definitions`. The proof development is kept separate in
  `Conjecture5.Proof`.
- On macOS, `lake comparator` may require `--inadvisably-no-sandbox` because
  `bubblewrap` is Linux-only. This is not recommended for untrusted solutions.
- If you change the statement of the main theorem, update both the challenge
  file and the configuration.

## Acknowledgment

The challenge layout follows the Comparator challenges in
[openai/NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler).
The built-in `lake comparator` command replaces the older external Comparator
package for Lean 4.35 and later.
