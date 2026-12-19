# Contributing

## Build

The project uses Lean 4.37.0, Mathlib, and Lake. With
[elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To build the Comparator challenge module (which intentionally contains a
`sorry`):

```sh
lake build ComparatorChallenges
```

The main `Conjecture5` library should build without `sorry` and without
user-declared axioms.

## Where to start

- Read [ROADMAP.md](ROADMAP.md) for the open problems and the path toward the
  original Conjecture 5.
- Read [docs/STATEMENT.md](docs/STATEMENT.md) for the exact formal statement and
  its scope.
- Read [docs/PROOF.md](docs/PROOF.md) for the proof outline and the list of
  hypotheses that the final proof does not use.
- Check the issue tracker for tasks labeled `roadmap` or `good first issue`.

## Style and conventions

- Keep `lake build` green on the `Conjecture5` target.
- Do not add `sorry` or new axioms to the main proof. The
  `ComparatorChallenges` library is the only place where a `sorry` placeholder
  is expected.
- Put reusable definitions in `Conjecture5/Definitions.lean`. Put proofs in
  `Conjecture5/Proof.lean` or in a new module under `Conjecture5/`.
- If you add a new module, import it from `Conjecture5.lean`. The `Conjecture5`
  glob in `lakefile.toml` already covers submodules.
- If you change the statement of the main theorem or the meaning of a
  hypothesis, update:
  - [docs/STATEMENT.md](docs/STATEMENT.md);
  - [docs/STATEMENT_zh.md](docs/STATEMENT_zh.md) (if the change affects the
    translated statement);
  - [docs/PROOF.md](docs/PROOF.md);
  - the Comparator challenge, if applicable.
- Document any new modeling assumption. Do not silently strengthen or weaken a
  hypothesis.
- When adding a new main result, add a Comparator challenge if feasible.

## Pull requests

Please run `lake build` before opening a pull request. CI will also build the
project. In the pull request description, state:

- what changed;
- whether the main theorem's statement changed;
- whether any new assumptions were added;
- whether the Comparator challenge was updated;
- which roadmap item (if any) the change addresses.

## Issues

Use the issue templates when possible. A useful issue includes:

- the precise mathematical or formal statement;
- the relevant file and declaration names;
- whether you have a counterexample, a proof sketch, or a formalization plan;
- any references to the literature.

## Licensing

By contributing, you agree that your contributions are licensed under the
Apache License 2.0. See [LICENSE](LICENSE).
